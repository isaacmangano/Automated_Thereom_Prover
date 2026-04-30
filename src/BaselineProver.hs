import Data.Char
import Data.List
import Parser.CustomProverParser
import CustomProverTypes(Formula (Pred, Not, And, Or, Implies, Forall, Exists), Term (Var, Func))
import Data.Time.Clock (getCurrentTime, diffUTCTime)
import Control.Exception (evaluate)
import Control.DeepSeq (force)
import Metrics

newtype Sequent = Sequent ([Formula], [Formula], Int)

type Counter = Int

data Side = L | R

data TPTP
    = FOF String String Formula 
    deriving (Show)

-- I.D Rule
-- _______________________
identity :: Sequent -> Bool
identity (Sequent (left, right, _)) = any (`elem` right) left

-- Helper Functions
-- ___________________
accuracy :: [Bool] -> Double
accuracy xs = fromIntegral (length (filter id xs)) / fromIntegral (length xs)

-- Replace variable
replace :: Formula -> String -> Counter -> Formula
replace (Pred name terms) matcher count = Pred name (map replaceTerm terms)
  where
    replaceTerm (Var x) | x == matcher = Var ("c" ++ show count)
    replaceTerm (Var x) = Var x

-- TODO: recurse for others
replace (Not f) v t = Not (replace f v t)
replace (And f1 f2) v t = And (replace f1 v t) (replace f2 v t)
replace (Or f1 f2) v t = Or (replace f1 v t) (replace f2 v t)
replace (Implies f1 f2) v t = Implies (replace f1 v t) (replace f2 v t)
replace (Forall x f) v t
  | x == v = Forall x f -- do not replace inside shadowed variable
  | otherwise = Forall x (replace f v t)
replace (Exists x f) v t
  | x == v = Exists x f
  | otherwise = Exists x (replace f v t)

-- Basic Operations (LEFT)
-- _______________________
processLeft :: Formula -> Counter -> ([([Formula], [Formula])], Counter)
processLeft (And f1 f2) i = ([([f1, f2], [])], i)
processLeft (Or f1 f2) i = ([([f1], []), ([f2], [])], i)
processLeft (Not f) i = ([([], [f])], i)
processLeft (Implies f1 f2) i = ([([f2], []), ([], [f1])], i)
-- Complex Operations (LEFT)
-- ______________________

-- FRESH c
processLeft (Exists v f) i = ([([replace f v (i + 1), Exists v f], [])], i + 1)
-- non-fresh c
processLeft (Forall v f) i = ([([replace f v i, Forall v f], [])], i)

-- Basic Operations (RIGHT)
-- ________________________
processRight :: Formula -> Counter -> ([([Formula], [Formula])], Counter)
processRight (Or f1 f2) i = ([([], [f1, f2])], i)
processRight (And f1 f2) i = ([([], [f1]), ([], [f2])], i)
processRight (Not f) i = ([([f], [])], i)
processRight (Implies f1 f2) i = ([([f1], [f2])], i)
-- Complex Operations (RIGHT)
-- ________________________

-- non-fresh c
processRight (Exists v f) i = ([([], [replace f v i, Exists v f])], i)
-- FRESH c
processRight (Forall v f) i = ([([], [replace f v (i + 1), Forall v f])], i + 1)

rulePriority :: Side -> Formula -> Int
rulePriority L (And _ _) = 1
rulePriority R (Or _ _) = 1
rulePriority _ (Not _) = 2
rulePriority R (Implies _ _) = 2
rulePriority L (Exists _ _) = 3
rulePriority R (Forall _ _) = 3
rulePriority L (Or _ _) = 4
rulePriority R (And _ _) = 4
rulePriority L (Implies _ _) = 4
rulePriority L (Forall _ _) = 5
rulePriority R (Exists _ _) = 5
rulePriority _ _ = 6

compareScore :: (Side, Formula) -> (Side, Formula) -> Ordering
compareScore (s1, f1) (s2, f2) =
  compare (rulePriority s1 f1) (rulePriority s2 f2)

getBestFormula :: [Formula] -> [Formula] -> (Side, Formula)
getBestFormula l r =
  minimumBy compareScore allFormulas
  where
    allFormulas =
      [(L, f) | f <- l] ++ [(R, f) | f <- r]

remove :: (Eq a) => a -> [a] -> [a]
remove _ [] = []
remove x (z : zs)
  | z == x = zs
  | otherwise = z : remove x zs

allPreds :: [Formula] -> [Formula] -> Bool
allPreds [] [] = True
allPreds l r =
  let combinedFormulas = l ++ r
   in all
        ( \f -> case f of
            Pred _ _ -> True
            _ -> False
        )
        combinedFormulas

processSequent :: Sequent -> Int -> Bool
processSequent (Sequent ([], [], i) ) _ = False
processSequent (Sequent (l, r, i) ) count
  | identity (Sequent (l, r, i) ) = True
  | count > 100 = False
  | allPreds l r = False
  | otherwise =
      let (s, f) = getBestFormula l r
       in case s of
            L ->
              let l' = remove f l
                  (branches, i') = processLeft f i
               in all
                    ( \(lAdd, rAdd) ->
                        processSequent (Sequent (lAdd ++ l', rAdd ++ r, i')) (count + 1)
                    )
                    branches
            R ->
              let r' = remove f r
                  (branches, i') = processRight f i
               in all
                    ( \(lAdd, rAdd) ->
                        processSequent (Sequent (lAdd ++ l, rAdd ++ r', i')) (count + 1)
                    )
                    branches

main :: IO ()
main =
  do
    content <- readFile "../problems/gen_problems/invalid_problems.txt"
    let results = parseFile content
    (isValidResults, times) <- fmap unzip $ mapM (\tptp -> do
      start <- getCurrentTime
      let ast = extractFormula tptp
      let result = (processSequent (Sequent ([], [ast], 1)) 0)
      evaluate (force result)
      end <- getCurrentTime
      let elapsedTime = (diffUTCTime end start)
      return (result, elapsedTime)
      ) results
    let resAccuracy = accuracy isValidResults
    print (show resAccuracy)
    let secs = map realToFrac times :: [Double]
    print ("mean: " ++ (show (mean secs)))
    print("variance: " ++ (show (sampleVariance secs)))
    print ("std dev: " ++ (show (sampleStdDeviation secs)))
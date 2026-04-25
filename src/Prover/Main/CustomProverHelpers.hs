module Prover.Main.CustomProverHelpers where
import CustomProverTypes
import Prelude
import Data.List ( minimumBy, nub )

-- Accuracy
-- =========
accuracy :: [Bool] -> Double
accuracy xs = fromIntegral (length (filter id xs)) / fromIntegral (length xs)

-- Formula Choice
-- ===============
getBestFormula :: [Formula] -> [Formula] -> (Side, Formula)
getBestFormula l r =
  minimumBy compareScore allFormulas
  where
    allFormulas =
      [(L, f) | f <- l] ++ [(R, f) | f <- r]

-- calls ->
compareScore :: (Side, Formula) -> (Side, Formula) -> Ordering
compareScore (s1, f1) (s2, f2) =
  compare (rulePriority s1 f1) (rulePriority s2 f2)

-- calls ->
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

-- Free Variable Choice
-- ======================
-- Part 1
getPredicatesWithVariable :: Formula -> String -> [String]
getPredicatesWithVariable (Pred name terms) matcherVar
  | (Var matcherVar) `elem` terms = [name]
  | otherwise = []
getPredicatesWithVariable (Not f) matcherVar = (getPredicatesWithVariable f matcherVar)
getPredicatesWithVariable (And f1 f2) matcherVar = nub ((getPredicatesWithVariable f1 matcherVar) ++ (getPredicatesWithVariable f2 matcherVar))
getPredicatesWithVariable (Or f1 f2) matcherVar = nub ((getPredicatesWithVariable f1 matcherVar) ++ (getPredicatesWithVariable f2 matcherVar))
getPredicatesWithVariable (Implies f1 f2) matcherVar = nub ((getPredicatesWithVariable f1 matcherVar) ++ (getPredicatesWithVariable f2 matcherVar))
getPredicatesWithVariable (Forall var f) matcherVar 
  | var == matcherVar = []
  | otherwise = (getPredicatesWithVariable f matcherVar)
getPredicatesWithVariable (Exists var f) matcherVar
  | var == matcherVar = []
  | otherwise = (getPredicatesWithVariable f matcherVar)

-- Part 2
getAllVariables :: Sequent -> [String] -> [Term]
getAllVariables (Sequent (ls, rs)) preds = nub (concatMap (\f -> getTermsThatMatchPredicates f preds) (ls ++ rs))

getTermsThatMatchPredicates :: Formula -> [String] -> [Term]
getTermsThatMatchPredicates (Pred name terms) matchNames
  -- | name `elem` matchNames = nub [v | Var v <- terms]
  | name `elem` matchNames = nub terms
  | otherwise = []
getTermsThatMatchPredicates (Not f) matchNames = nub ((getTermsThatMatchPredicates f) matchNames)
getTermsThatMatchPredicates (And f1 f2) matchNames = nub ((getTermsThatMatchPredicates f1 matchNames) ++ (getTermsThatMatchPredicates f2 matchNames))
getTermsThatMatchPredicates (Or f1 f2) matchNames = nub ((getTermsThatMatchPredicates f1 matchNames) ++ (getTermsThatMatchPredicates f2 matchNames))
getTermsThatMatchPredicates (Implies f1 f2) matchNames = nub ((getTermsThatMatchPredicates f1 matchNames) ++ (getTermsThatMatchPredicates f2 matchNames))
getTermsThatMatchPredicates (Forall var f) matchNames = nub ((getTermsThatMatchPredicates f) [name | name <- matchNames, name /= var])
getTermsThatMatchPredicates (Exists var f) matchNames = nub ((getTermsThatMatchPredicates f) [name | name <- matchNames, name /= var])

-- Remove Formula From Sequent
-- ============================
remove :: (Eq a) => a -> [a] -> [a]
remove _ [] = []
remove x (z : zs)
  | z == x = zs
  | otherwise = z : remove x zs

-- Replace variable
-- =================
replace :: Formula -> String -> Term -> Formula
replace (Pred name terms) matcher newTerm = Pred name (map replaceTerm terms)
  where
    replaceTerm (Var name) 
      | name == matcher = newTerm
      | otherwise = Var name
    -- replaceTerm (Var x) = Var x
    -- replaceTerm f = f
    replaceTerm (Func name terms) = Func name (map replaceTerm terms)

-- TODO: recurse for others
replace (Not f) v t = Not (replace f v t)
replace (And f1 f2) v t = And (replace f1 v t) (replace f2 v t)
replace (Or f1 f2) v t = Or (replace f1 v t) (replace f2 v t)
replace (Implies f1 f2) v t = Implies (replace f1 v t) (replace f2 v t)
replace (Forall x f) v t
  | x == v = Forall x f -- do not replace inside shadowed variable
  | otherwise = Forall x (replace f v t)
replace (Exists x f) v t
  | x == v = Exists x f -- do not replace inside shadowed variable
  | otherwise = Exists x (replace f v t)
{-# LANGUAGE LambdaCase #-}
import Control.Monad.State
import Data.Char ()
import Data.List ( minimumBy, nub )
import TptpParser

newtype Sequent = Sequent ([Formula], [Formula])
type Counter = Int
type Variable = String

data St = St
  { counter :: Counter,
    usedVariables :: [Variable]
  }

type M = StateT St IO

newtype SkolemSt = SkolemSt { skolemCounter :: Int }

type SkolemM = State SkolemSt

freshSkolem :: SkolemM String
freshSkolem = do
  st <- get
  let i = skolemCounter st
  put (SkolemSt  (i + 1))
  return ("sk" ++ (show i))

data Side = L | R deriving (Eq, Show)

-- make this add the fresh variable to usedVariables and just spit out the variable string

fresh :: M String
fresh = do
  st <- get
  let i = counter st
  put st {counter = i + 1}
  let var = "c" ++ show (i)
  addVariable var
  vars <- gets usedVariables
  liftIO $ print (show vars)
  return var

addVariable :: Variable -> M ()
addVariable v = do
  st <- get
  put st {usedVariables = v : usedVariables st}

-- I.D Rule
-- _______________________
identity :: Sequent -> Bool
identity (Sequent (left, right)) =
  any match left
  where
    match (Pred name terms) = Pred name terms `elem` right
    match _ = False

-- Helper Functions
-- ___________________

-- Replace variable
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



-- getVariableDomain :: Formula -> String -> [String]
-- getVariableDomain Exists var formula 

-- pattern match for Pred and replace v with "c" ++ i else recursivly search nested formulas
-- replace (Exists v f) i =
-- Basic Operations (LEFT)
-- _______________________
processLeft :: Formula -> M [Sequent]
processLeft (And f1 f2) = return [Sequent ([f1, f2], [])]
processLeft (Or f1 f2) = return [Sequent ([f1], []), Sequent ([f2], [])]
processLeft (Not f) = return [Sequent ([], [f])]
processLeft (Implies f1 f2) = return [Sequent ([f2], []), Sequent ([], [f1])]

-- Complex Operations (LEFT)
-- ______________________

-- FRESH c
processLeft (Exists v f) = do
  var <- fresh
  -- let var = "c" ++ show c
  return [Sequent ([replace f v (Var var)], [])]
-- non-fresh c
processLeft (Forall v f) = error "shouldn't call process left for forall left"
  -- do
  -- return [Sequent ([f], [])]
  -- get a variable that is used already (use state)
  -- vars <- gets usedVariables
  -- let vars = getVariableChoiceDomain f v
  -- case vars of
  --   -- (var : _) -> return [Sequent ([replace f v var, Forall v f], [])]
  --   [] -> do
  --     var <- fresh
  --     -- let var = "c" ++ show i
  --     return [Sequent ([replace f v var], [])]
  --   vars -> do
  --     -- TODO: implement backtracking
  --     let var = last vars
  --     liftIO $ print var
  --     return [Sequent ([replace f v (last vars)], [])]

-- Basic Operations (RIGHT)
-- ________________________
processRight :: Formula -> M [Sequent]
processRight (Or f1 f2) = return [Sequent ([], [f1, f2])]
processRight (And f1 f2) = return [Sequent ([], [f1]), Sequent ([], [f2])]
processRight (Not f) = return [Sequent ([f], [])]
processRight (Implies f1 f2) = return [Sequent ([f1], [f2])]
-- Complex Operations (RIGHT)
-- ________________________

-- non-fresh c
processRight (Exists v f) = error "Exists on the right shouldn't be called"
  -- do
  -- return [Sequent ([],[f])]
  -- vars <- gets usedVariables

  -- let vars = getVariableChoiceDomain f v
  -- let var = "c" ++ show i
  -- case vars of
  --   -- (var : _) -> return [Sequent ([], [replace f v var, Exists v f])]
  --   [] -> do
  --     var <- fresh
  --     -- let var = "c" ++ show i
  --     return [Sequent ([], [replace f v var])]
  --   vars -> do
  --     let var = last vars
  --     liftIO $ print var
  --     return [Sequent ([], [replace f v (last vars)])]
-- FRESH c
processRight (Forall v f) = do
  var <- fresh
  -- let var = "c" ++ show c
  return [Sequent ([], [replace f v (Var var)])]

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
        ( \case
            Pred _ _ -> True
            _ -> False
        )
        combinedFormulas

processSequent :: Sequent -> M Bool
processSequent (Sequent ([], [])) = return False
processSequent (Sequent (l, r))
  | identity (Sequent (l, r)) = do
      liftIO $ putStrLn ("Left:" ++ show l ++ ", Right: " ++ show r)
      return True
  | allPreds l r = do
      liftIO $ putStrLn ("Left:" ++ show l ++ ", Right: " ++ show r)
      return False
  | otherwise = do
      liftIO $ putStrLn ("Left:" ++ show l ++ ", Right: " ++ show r)
      let (s, f) = getBestFormula l r
      liftIO $ putStrLn ("chosen side: " ++ (show s) ++ ", chosen formula: " ++ (show f))
      case (s, f) of
        (L, (Forall v f)) -> do
          -- let preds = getAllPredicates (Sequent (l, r)) v
          let preds = getPredicatesWithVariable f v
          liftIO $ putStrLn ("predicates: " ++ (show preds))
          let vars = getAllVariables (Sequent (l, r)) preds
          -- let vars = getVariableChoiceDomain (Sequent (l,r)) v
          liftIO $ putStrLn ("var domain: " ++ (show vars))
          let l' = remove (Forall v f) l
          -- map through all vars and backtrack
          -- (((Sequent (Forall v f, _)): _), vars) <- processLeft f
          results <-
            mapM
              ( \var -> 
              -- processSequent (Sequent ([replace f v var] ++ l, r))
              processSequent (Sequent ([replace f v var] ++ l', r))
              ) vars
          if or results
            then return True
            else do
              -- TODO: broken due to creating fresh globally not just for this branch
              st <- get
              result <- liftIO $ evalStateT (
                do
                  fr <- fresh
                  -- processSequent (Sequent ([replace f v fr] ++ l, r))
                  processSequent (Sequent ([replace f v (Var fr)] ++ l', r))
                ) st
              return result

        (L, _) -> do
          let l' = remove f l
          branches <- processLeft f
          results <-
            mapM
              ( \(Sequent (lAdd, rAdd)) ->
                  processSequent (Sequent (lAdd ++ l', rAdd ++ r))
              )
              branches
          return (and results) -- for validity
          -- return (or results) -- for satisfiability
        (R, (Exists v f)) -> do
          let preds = getPredicatesWithVariable f v
          liftIO $ putStrLn ("predicates: " ++ (show preds))
          let vars = getAllVariables (Sequent (l, r)) preds
          -- let vars = getVariableChoiceDomain (Sequent (l,r)) v
          liftIO $ putStrLn ("var domain: " ++ (show vars))
          -- let vars = getVariableChoiceDomain (Sequent (l,r)) v
          -- liftIO $ putStrLn ("var domain: " ++ (show vars))
          let r' = remove (Exists v f) r
          -- map through all vars and backtrack
          -- (((Sequent (_, Forall v f)): _), vars) <- processLeft f
          results <-
            mapM
              ( \var -> 
              -- processSequent (Sequent (l, [replace f v var] ++ r))
              processSequent (Sequent (l, [replace f v var] ++ r'))
              ) vars
          if (or results) 
            then return True 
            else do
            -- TODO: broken due to creating fresh globally not just for this branch
            st <- get
            result <- liftIO $ evalStateT (
              do
                fr <- fresh
                -- processSequent (Sequent (l, [replace f v fr] ++ r))
                processSequent (Sequent (l, [replace f v (Var fr)] ++ r'))
              ) st
            return result
        (R, _) -> do
          let r' = remove f r
          branches <- processRight f
          results <-
            mapM
              ( \(Sequent (lAdd, rAdd)) ->
                  processSequent (Sequent (lAdd ++ l, rAdd ++ r'))
              )
              branches
          return (and results) -- for validity
          -- return (or results) -- for satisfiability

getVariablesFromFormula :: Formula -> [Variable]
getVariablesFromFormula (Pred _ vs) = nub [v | Var v <- vs]
getVariablesFromFormula (Not f) = nub (getVariablesFromFormula f)
getVariablesFromFormula (And f1 f2) = nub (getVariablesFromFormula f1 ++ getVariablesFromFormula f2)
getVariablesFromFormula (Or f1 f2) = nub (getVariablesFromFormula f1 ++ getVariablesFromFormula f2)
getVariablesFromFormula (Implies f1 f2) = nub (getVariablesFromFormula f1 ++ getVariablesFromFormula f2)
getVariablesFromFormula (Forall _ f) = nub (getVariablesFromFormula f)
getVariablesFromFormula (Exists _ f) = nub (getVariablesFromFormula f)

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

getVariableChoiceDomain :: Sequent -> String -> [Term]
getVariableChoiceDomain seq var = getAllVariables seq preds
  where preds = getAllPredicates seq var

getAllPredicates :: Sequent -> String -> [String]
getAllPredicates (Sequent (ls, rs)) var = nub (concatMap (\f -> getPredicatesWithVariable f var) (ls ++ rs))

getAllVariables :: Sequent -> [String] -> [Term]
getAllVariables (Sequent (ls, rs)) preds = nub (concatMap (\f -> getTermsThatMatchPredicates f preds) (ls ++ rs))

tableauForm :: Formula -> Formula
tableauForm (Pred name terms) = (Pred name terms)
tableauForm (Not (Pred name terms)) = (Not (Pred name terms))
tableauForm (Not (Or left right)) = And (tableauForm (Not left)) (tableauForm (Not right))
tableauForm (Not (And left right)) = Or (tableauForm (Not left)) (tableauForm (Not right))
tableauForm (Not (Exists v f)) = Forall v (tableauForm (Not f))
tableauForm (Not (Forall v f)) = Exists v (tableauForm (Not f))
tableauForm (Not (Not f)) = tableauForm f
tableauForm (Or left right) = Or (tableauForm left) (tableauForm right)
tableauForm (And left right) = And (tableauForm left) (tableauForm right)
tableauForm (Exists v f) = Exists v (tableauForm f)
tableauForm (Forall v f) = Forall v (tableauForm f)

skolemise :: Formula -> [String] -> SkolemM Formula
skolemise (Exists v f) deps = do
  funcName <- freshSkolem
  skolemise (skolemReplace f v (Func funcName (map Var deps))) deps
skolemise (Forall v f) deps = Forall v <$> (skolemise f (v:deps))
skolemise (Pred name terms) _ = return (Pred name terms)
skolemise (Not f) deps = Not <$> (skolemise f deps)
skolemise (And f1 f2) deps = And <$> (skolemise f1 deps) <*> (skolemise f2 deps)
skolemise (Or f1 f2) deps = Or <$> (skolemise f1 deps) <*> (skolemise f2 deps)

skolemReplace :: Formula -> String -> Term -> Formula
skolemReplace (Pred name terms) matcher skFunc = Pred name (map replaceTerm terms)
  where
    replaceTerm (Var x) 
      | x == matcher = skFunc
      | otherwise = Var x
    replaceTerm (Func name terms) = (Func name terms)
skolemReplace (Not f) matcher t = Not (skolemReplace f matcher t)
skolemReplace (And f1 f2) matcher t = And (skolemReplace f1 matcher t) (skolemReplace f2 matcher t)
skolemReplace (Or f1 f2) matcher t = Or (skolemReplace f1 matcher t) (skolemReplace f2 matcher t)
skolemReplace (Implies f1 f2) matcher t = Implies (skolemReplace f1 matcher t) (skolemReplace f2 matcher t)
skolemReplace (Forall x f) matcher t
  | x == matcher = Forall x f -- do not skolemReplace inside shadowed matcherariable
  | otherwise = Forall x (skolemReplace f matcher t)
skolemReplace (Exists x f) matcher t
  | x == matcher = Exists x f -- do not skolemReplace inside shadowed matcherariable
  | otherwise = Exists x (skolemReplace f matcher t)


accuracy :: [Bool] -> Double
accuracy xs = fromIntegral (length (filter id xs)) / fromIntegral (length xs)

main :: IO ()
main =
  do
    -- let input = "fof(test1, conjecture, ![X]: ?[Y]: p(X,Y))."
    -- let input = "fof(test4, conjecture, ![X]: ?[Y]: ![Z]: ?[W]: p(X,Y,Z,W))."
    -- let input = "fof(v1,conjecture, ![X]: (((p(X) => h(X)) & (p(X) => t(X))) => (p(X) => (h(X) & t(X)))) )."
    -- let tokens = tokenize input
    -- let (ast, _) = parseTPTP tokens
    -- let tableau = tableauForm (Not ast)
    -- print (show tableau)
    -- let skolemised = evalState (skolemise tableau []) (SkolemSt 0)
    -- -- print (skolemised)
    -- result <- evalStateT (processSequent (Sequent ([skolemised], []))) St {counter = 1, usedVariables = []}
    -- print (result)
    
    content <- readFile "problems/minimal_problems.txt"
    let results = parseFile content
    print (length results)
    mapM_ print results
    isValidResults <- mapM (\tptp -> do
      let ast = extractFormula tptp
      let tableau = tableauForm (Not ast)
      let skolemised = evalState (skolemise tableau []) (SkolemSt 0)
      -- TODO: instatitate exist qunatifiers with fresh variables, skolemise if neccesary
      -- TODO: instantiate forall quantifiers with free variables
      -- result <- evalStateT (processSequent (Sequent ([], [ast]))) St {counter = 1, usedVariables = []}
      result <- evalStateT (processSequent (Sequent ([skolemised], []))) St {counter = 1, usedVariables = []}
      print result
      return result
      ) results
    let resAccuracy = accuracy isValidResults
    print (show resAccuracy)
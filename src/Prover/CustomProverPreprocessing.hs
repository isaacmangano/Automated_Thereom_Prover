module Prover.CustomProverPreprocessing where
import CustomProverTypes
import Prover.CustomProverState

-- Step 1
-- =======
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

-- Step 2
-- ========
skolemise :: Formula -> [String] -> SkolemM Formula
skolemise (Exists v f) deps = do
  funcName <- freshSkolem
  skolemise (skolemReplace f v (Func funcName (map Var deps))) deps
skolemise (Forall v f) deps = Forall v <$> (skolemise f (v:deps))
skolemise (Pred name terms) _ = return (Pred name terms)
skolemise (Not f) deps = Not <$> (skolemise f deps)
skolemise (And f1 f2) deps = And <$> (skolemise f1 deps) <*> (skolemise f2 deps)
skolemise (Or f1 f2) deps = Or <$> (skolemise f1 deps) <*> (skolemise f2 deps)

-- calls ->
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
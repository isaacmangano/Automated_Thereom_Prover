module Prover.Main.CustomProverProver where
import CustomProverTypes
import Prover.Main.CustomProverBranching
import Prover.Main.CustomProverHelpers
import Prover.Main.CustomProverGoals
import Prover.CustomProverState
import Control.Monad.State

-- Main outer function
-- =====================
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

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
      return True
  | allPreds l r = do
      return False
  | otherwise = do
      let (s, f) = getBestFormula l r
      case (s, f) of
        (L, (Forall v f)) -> do
          let preds = getPredicatesWithVariable f v
          let vars = getAllVariables (Sequent (l, r)) preds
          let l' = remove (Forall v f) l
          results <-
            mapM
              ( \var -> 
              processSequent (Sequent ([replace f v var] ++ l', r))
              ) vars
          if or results
            then return True
            else do
              st <- get
              result <- liftIO $ evalStateT (
                do
                  fr <- fresh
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
          return (and results)
        (R, (Exists v f)) -> do
          let preds = getPredicatesWithVariable f v
          let vars = getAllVariables (Sequent (l, r)) preds
          let r' = remove (Exists v f) r
          results <-
            mapM
              ( \var -> 
              processSequent (Sequent (l, [replace f v var] ++ r'))
              ) vars
          if (or results) 
            then return True 
            else do
            st <- get
            result <- liftIO $ evalStateT (
              do
                fr <- fresh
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
          return (and results)

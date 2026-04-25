{-# LANGUAGE LambdaCase #-}
module Prover.Main.CustomProverGoals where
import CustomProverTypes

-- I.D Rule (return TRUE)
-- =======================
identity :: Sequent -> Bool
identity (Sequent (left, right)) =
  any match left
  where
    match (Pred name terms) = Pred name terms `elem` right
    match _ = False

-- All Predicates (return FALSE)
-- =======================================================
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

module Prover.Main.CustomProverBranching where
import CustomProverTypes
import Prover.CustomProverState
import Prover.Main.CustomProverHelpers

-- Left Processing
-- ================
processLeft :: Formula -> M [Sequent]
processLeft (And f1 f2) = return [Sequent ([f1, f2], [])]
processLeft (Or f1 f2) = return [Sequent ([f1], []), Sequent ([f2], [])]
processLeft (Not f) = return [Sequent ([], [f])]
processLeft (Implies f1 f2) = return [Sequent ([f2], []), Sequent ([], [f1])]
processLeft (Exists v f) = error "should not exist after skolemisation"
processLeft (Forall v f) = error "shouldn't call process left for forall left"

-- Right Processing
-- =================
processRight :: Formula -> M [Sequent]
processRight (Or f1 f2) = return [Sequent ([], [f1, f2])]
processRight (And f1 f2) = return [Sequent ([], [f1]), Sequent ([], [f2])]
processRight (Not f) = return [Sequent ([f], [])]
processRight (Implies f1 f2) = return [Sequent ([f1], [f2])]
processRight (Forall v f) = error "Should not be called due to skolemisation"
processRight (Exists v f) = error "Exists on the right shouldn't be called here"
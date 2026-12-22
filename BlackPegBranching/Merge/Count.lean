import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs


import BlackPegBranching.Util
import BlackPegBranching.Basic
import BlackPegBranching.Combos
import BlackPegBranching.Merge.Defs
import BlackPegBranching.Merge.Complete

/-! Proofs of correctness of solution counting -/

variable {l r : ℕ}

open Basic
open Combos

namespace Merge


lemma leaf_eq_of_mem {nights : List (Night l r)} {s t : State l r} {M : Matches l r}
  (hs : Disjoint s.yes s.no) (ht : t ∈ generatePartialSolutions nights s)
    (hM : M ∈ t.ext) :
    t = ⟨(s.yes ∪ s.no ∪ guessUnion nights) ∩ M,
         (s.yes ∪ s.no ∪ guessUnion nights) \ M⟩ := by
         sorry

-- todo use: M ∈ t.ext -> t fixed function of M, N, s; If M is the same for two leafs
-- then t is the same
theorem leaves_disjoint (nights : List (Night l r)) {s : State l r}
    (hs : Disjoint s.yes s.no) :
    Set.PairwiseDisjoint (↑(generatePartialSolutions nights s) : Set (State l r)) State.ext := by
    sorry

theorem card_solutions (nights : List (Night l r)) {s : State l r}
    (hs : Disjoint s.yes s.no) :
    (s.ext.filter (fun M => consistent nights M)).card =
     (∑ t ∈ generatePartialSolutions nights s, t.ext.card) := by
  rw [generatePartialSolutions_ext_eq nights hs]
  exact Finset.card_biUnion (leaves_disjoint nights hs)

--todo: show generate_complete_solutions t = t.ext

end Merge

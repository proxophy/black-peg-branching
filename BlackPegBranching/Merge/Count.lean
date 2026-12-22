import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs


import BlackPegBranching.Util
import BlackPegBranching.Basic
import BlackPegBranching.Combos
import BlackPegBranching.Merge.Defs
import BlackPegBranching.Merge.Sound
import BlackPegBranching.Merge.Complete

/-! Proofs of correctness of solution counting -/

variable {l r : ℕ}

open Basic
open Combos

namespace Merge

lemma decided_eq {nights : List (Night l r)} {s t : State l r} (hs : Disjoint s.yes s.no)
  (ht : t ∈ generatePartialSolutions nights s) :
    t.yes ∪ t.no = s.yes ∪ s.no ∪ guessUnion nights := by
  have inv := generatePartialSolutions_inv hs ht
  apply Finset.Subset.antisymm inv.support
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rw [Finset.mem_union] at hp ⊢
    rcases hp with hp | hp
    · have hym := inv.yes_mono
      exact Or.inl (hym hp)
    · have hnm := inv.no_mono
      exact Or.inr (hnm hp)
  · rw [← guessUnion_mem] at hp
    obtain ⟨N, hN, hpN⟩ := hp
    have hni := inv.nights N hN
    exact hni.1 hpN

lemma leaf_eq_of_mem {nights : List (Night l r)} {s t : State l r} {M : Matches l r}
  (hs : Disjoint s.yes s.no) (ht : t ∈ generatePartialSolutions nights s)
    (hM : M ∈ t.ext) :
    t = ⟨(s.yes ∪ s.no ∪ guessUnion nights) ∩ M,
         (s.yes ∪ s.no ∪ guessUnion nights) \ M⟩ := by
  let U := s.yes ∪ s.no ∪ guessUnion nights
  have inv := generatePartialSolutions_inv hs ht
  let hts := decided_eq hs ht
  have hyes : t.yes = U ∩ M := by
    ext p
    dsimp [U]
    rw [Finset.mem_inter]
    constructor <;> intro hp
    · have hpyn : p ∈ t.yes ∪ t.no := Finset.mem_union_left t.no hp
      rw [hts] at hpyn
      constructor
      · exact hpyn
      · exact ext_mem_matches hM hp
    · rw [← hts] at hp
      obtain ⟨hpt, hpm⟩ := hp
      rw [Finset.mem_union] at hpt
      rcases hpt with hpt | hpt
      · exact hpt
      · rw [State.ext, Finset.mem_filter] at hM
        apply hM.2.2 at hpt
        contradiction
  have hno : t.no = U \ M := by
    rw [State.ext, Finset.mem_filter] at hM
    ext p
    dsimp [U]
    rw [Finset.mem_sdiff]
    constructor <;> intro hp
    · have hpyn : p ∈ t.yes ∪ t.no := by exact Finset.mem_union_right t.yes hp
      rw [hts] at hpyn
      constructor
      · exact hpyn
      · apply hM.2.2
        exact hp
    · rw [← hts] at hp
      obtain ⟨hpt, hpm⟩ := hp
      rw [Finset.mem_union] at hpt
      rcases hpt with hpt | hpt
      · apply hM.2.1 at hpt
        contradiction
      · exact hpt
  cases t with
  | mk y n =>
    simp only [State.mk.injEq]
    exact ⟨hyes, hno⟩

#check leaf_eq_of_mem
-- M ∈ t.ext -> t fixed function of M, N, s; If M is the same for two leafs
-- for same s and nights, then both t are the same
theorem leaves_disjoint (nights : List (Night l r)) {s : State l r}
    (hs : Disjoint s.yes s.no) :
    Set.PairwiseDisjoint (↑(generatePartialSolutions nights s) : Set (State l r)) State.ext := by
    intro a ha b hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro M hM1 hM2
    have hlea := leaf_eq_of_mem hs ha hM1
    have hleb := leaf_eq_of_mem hs hb hM2
    have: a = b := by exact cast (congrArg (Eq a) (id (Eq.symm hleb))) hlea
    contradiction

theorem card_solutions (nights : List (Night l r)) {s : State l r}
    (hs : Disjoint s.yes s.no) :
    (s.ext.filter (fun M => consistent nights M)).card =
     (∑ t ∈ generatePartialSolutions nights s, t.ext.card) := by
  rw [generatePartialSolutions_ext_eq nights hs]
  exact Finset.card_biUnion (leaves_disjoint nights hs)

--todo: show generate_complete_solutions t = t.ext

end Merge

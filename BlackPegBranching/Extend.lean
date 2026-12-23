
import Mathlib.Data.Finset.Sort

import BlackPegBranching.Basic

/-! Modeling extension after generate_complete_solutions -/

open Basic
namespace Extend

variable {l r : ℕ}

-- intermediate version
def completeOn (P : Finset (Pair l r)) (B : Finset (Fin r)) (L : Finset (Fin l)) :
    Finset (Matches l r) :=
  P.powerset.filter fun M =>
    matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M

def completeOnFast (P : Finset (Pair l r)) (B : Finset (Fin r)) (L : Finset (Fin l)) :
    Finset (Matches l r) :=
  (P.powersetCard B.card).filter fun M =>
    matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M




theorem completeOnFast_eq {P : Finset (Pair l r)} {B : Finset (Fin r)} {L : Finset (Fin l)}
    (hP : ∀ p ∈ P, p.2 ∈ B) :
    completeOnFast P B L = completeOn P B L := by

  sorry

theorem mem_completeOn {P : Finset (Pair l r)} {B : Finset (Fin r)} {L : Finset (Fin l)}
    {M : Matches l r} :
    M ∈ completeOn P B L ↔
      M ⊆ P ∧ matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M := by
  sorry

def completeBetween (A : Finset (Fin l)) (B : Finset (Fin r)) : Finset (Matches l r) :=
  completeOn (A ×ˢ B) B A

theorem mem_completeBetween {A : Finset (Fin l)} {B : Finset (Fin r)} {M : Matches l r} :
    M ∈ completeBetween A B ↔
      M ⊆ A ×ˢ B ∧ matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M)
        ∧ ∀ a ∈ A, ∃ b, (a, b) ∈ M := by
  sorry
  -- rw [completeBetween, Finset.mem_filter, Finset.mem_powersetCard]
  -- constructor <;> intro hM
  -- · exact ⟨hM.1.1, hM.1.2, hM.2.1, hM.2.2⟩
  -- · exact ⟨⟨hM.1, hM.2.1⟩, hM.2.2.1, hM.2.2.2⟩

theorem completeBetween_univ :
    completeBetween (Finset.univ : Finset (Fin l)) (Finset.univ : Finset (Fin r))
      = allCompleteMatches := by
  ext M
  constructor <;> intro hM
  · rw [mem_completeBetween] at hM
    rw [allCompleteMatches, Finset.mem_filter]
    constructor
    · simp only [Finset.mem_univ]
    · rw [IsComplete]
      refine ⟨?_,?_,?_⟩
      ·
        sorry
      · sorry
        -- have h := hM.2.2.2.1
        -- simp only [Finset.mem_univ, forall_const] at h
        -- exact h
      · sorry
        -- have h := hM.2.2.2.2
        -- simp only [Finset.mem_univ, forall_const] at h
        -- exact h
  ·
    sorry

theorem card_eq_of_covering {M : Matches l r} {B : Finset (Fin r)}
    (hmem : ∀ p ∈ M, p.2 ∈ B) (hi : matchesInjective M)
    (hr : ∀ b ∈ B, ∃ a, (a, b) ∈ M) : M.card = B.card := by
  sorry

theorem card_of_mem_completeBetween {A : Finset (Fin l)} {B : Finset (Fin r)} {M : Matches l r}
    (hM : M ∈ completeBetween A B) : M.card = B.card := by
  -- Prod.snd is a bijection from M to B:
  -- injective by matchesInjective, surjective by coverage, and M ⊆ A ×ˢ B maps into B
  sorry

def freeRights (t : State l r) : Finset (Fin r) :=
  Finset.univ.filter fun j => ∀ i, (i, j) ∉ t.yes

def freeLefts (t : State l r) : Finset (Fin l) :=
  Finset.univ.filter fun i => ∀ j, (i, j) ∉ t.yes

def completions (t : State l r) : Finset (Matches l r) :=
  ((completeOn (Finset.univ ×ˢ freeRights t) (freeRights t) (freeLefts t)).image
      fun C => t.yes ∪ C).filter
    fun M => IsComplete M ∧ Disjoint t.no M


theorem completions_eq_ext (t : State l r) : completions t = t.ext := by
  sorry


--todo : recursive extend
-- def assign : List (Fin r) → Finset (Fin l) → Finset (Matches l r)
--   | [], _ => {∅}
--   | b :: bs, A => A.biUnion fun a => (assign bs A).image (insert (a, b))

-- theorem assign_eq (A : Finset (Fin l)) (B : Finset (Fin r)) :
--     assign (B.sort (· ≤ ·)) A = completeBetween A B := by sorry

end Extend

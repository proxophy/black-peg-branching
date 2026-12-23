
import Mathlib.Data.Finset.Sort

import BlackPegBranching.Basic
import BlackPegBranching.Merge.Complete

/-! Modeling extension after generate_complete_solutions -/

open Basic
open Merge
namespace Extend

variable {l r : ℕ}

theorem card_eq_of_covering {M : Matches l r} {B : Finset (Fin r)}
    (hmem : ∀ p ∈ M, p.2 ∈ B) (hi : matchesInjective M)
    (hr : ∀ b ∈ B, ∃ a, (a, b) ∈ M) : M.card = B.card := by
  apply Nat.le_antisymm
  · apply Finset.card_le_card_of_injOn (f := Prod.snd)
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      apply hmem at hp
      exact hp
    · intro ⟨i,k⟩ hp ⟨j,k'⟩ hq hk
      rw [Finset.mem_coe] at hp hq
      simp only at hk
      rw [← hk] at ⊢ hq
      simp only [Prod.mk.injEq, and_true]
      exact hi i j k hp hq
  · have hsub : B ⊆ M.image Prod.snd := by
      intro i hi
      simp only [Finset.mem_image, Prod.exists, exists_eq_right]
      exact hr i hi
    have h2 : (M.image Prod.snd).card ≤ M.card := by
      exact Finset.card_image_le
    trans (M.image Prod.snd).card
    · exact Finset.card_le_card hsub
    · exact h2

-- intermediate version
def completeOn (P : Finset (Pair l r)) (B : Finset (Fin r)) (L : Finset (Fin l)) :
    Finset (Matches l r) :=
  P.powerset.filter fun M =>
    matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M

def completeOnFast (P : Finset (Pair l r)) (B : Finset (Fin r)) (L : Finset (Fin l)) :
    Finset (Matches l r) :=
  (P.powersetCard B.card).filter fun M =>
    matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M

theorem mem_completeOn {P : Finset (Pair l r)} {B : Finset (Fin r)} {L : Finset (Fin l)}
    {M : Matches l r} :
    M ∈ completeOn P B L ↔
      M ⊆ P ∧ matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M := by
  rw [completeOn, Finset.mem_filter, Finset.mem_powerset]

theorem mem_completeOnFast {P : Finset (Pair l r)} {B : Finset (Fin r)} {L : Finset (Fin l)}
    {M : Matches l r} (hP : ∀ p ∈ P, p.2 ∈ B) :
    M ∈ completeOnFast P B L ↔
      M ⊆ P ∧ matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M) ∧ ∀ a ∈ L, ∃ b, (a, b) ∈ M := by
  rw [completeOnFast, Finset.mem_filter]
  constructor <;> intro hM
  · have h := hM.1
    rw [Finset.mem_powersetCard] at h
    exact ⟨h.1, hM.2⟩
  · rw [Finset.mem_powersetCard]
    have hc : Finset.card M = B.card := by
      apply card_eq_of_covering
      · intro p hp
        apply hP
        exact hM.1 hp
      · exact hM.2.1
      · exact hM.2.2.1
    exact ⟨⟨hM.1, hc⟩, hM.2⟩


theorem completeOnFast_eq {P : Finset (Pair l r)} {B : Finset (Fin r)} {L : Finset (Fin l)}
    (hP : ∀ p ∈ P, p.2 ∈ B) :
    completeOnFast P B L = completeOn P B L := by
  ext M
  rw [mem_completeOnFast hP, mem_completeOn]


def completeBetween (A : Finset (Fin l)) (B : Finset (Fin r)) : Finset (Matches l r) :=
  completeOnFast (A ×ˢ B) B A

theorem mem_completeBetween {A : Finset (Fin l)} {B : Finset (Fin r)} {M : Matches l r} :
    M ∈ completeBetween A B ↔
      M ⊆ A ×ˢ B ∧ matchesInjective M ∧ (∀ b ∈ B, ∃ a, (a, b) ∈ M)
        ∧ ∀ a ∈ A, ∃ b, (a, b) ∈ M := by
  rw [completeBetween]
  have hP : ∀ p ∈ (A ×ˢ B), p.2 ∈ B := by
    simp only [Finset.mem_product, and_imp, imp_self, implies_true]
  rw [mem_completeOnFast hP]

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
      simp only [Finset.mem_univ, forall_const] at hM
      exact hM.2
  · rw [mem_completeBetween]
    rw [mem_allCompleteMatches, IsComplete] at hM
    simp only [Finset.univ_product_univ, Finset.subset_univ, Finset.mem_univ, forall_const,
      true_and]
    exact hM

#check card_eq_of_covering

theorem card_of_mem_completeBetween {A : Finset (Fin l)} {B : Finset (Fin r)} {M : Matches l r}
    (hM : M ∈ completeBetween A B) : M.card = B.card := by
  rw [mem_completeBetween] at hM
  apply card_eq_of_covering
  · intro p hp
    have hs := hM.1
    apply hs at hp
    simp only [Finset.mem_product] at hp
    exact hp.2
  · exact hM.2.1
  · exact hM.2.2.1

def freeRights (t : State l r) : Finset (Fin r) :=
  Finset.univ.filter fun j => ∀ i, (i, j) ∉ t.yes

def freeLefts (t : State l r) : Finset (Fin l) :=
  Finset.univ.filter fun i => ∀ j, (i, j) ∉ t.yes

def completions (t : State l r) : Finset (Matches l r) :=
  ((completeOnFast (Finset.univ ×ˢ freeRights t) (freeRights t) (freeLefts t)).image
      fun C => t.yes ∪ C).filter
    fun M => IsComplete M ∧ Disjoint t.no M


theorem completions_eq_ext (t : State l r) : completions t = t.ext := by
  ext M
  rw [mem_ext_iff]
  rw [completions, Finset.mem_filter, Finset.mem_image]
  constructor <;> intro hM
  · obtain ⟨⟨a, ha⟩, hMc, hMtn⟩ := hM
    refine ⟨hMc, ?_, hMtn⟩
    rw [← ha.2]
    exact Finset.subset_union_left
  · refine ⟨?_, hM.1, hM.2.2⟩
    use M \ t.yes
    have hP: ∀ p ∈ (Finset.univ: Finset (Fin l)) ×ˢ freeRights t, p.2 ∈ freeRights t := by
      simp only [Finset.mem_product, Finset.mem_univ, true_and, imp_self, implies_true]
    rw [mem_completeOnFast hP]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and]
      rw [freeRights, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      intro i
      have hi := hM.1.1
      rw [matchesInjective] at hi
      by_cases hc: i = p.1
      · rw [hc]
        exact hp.2
      · by_contra hcon
        apply hM.2.1 at hcon
        specialize hi i p.1 p.2 hcon hp.1
        contradiction
    · have hsub: M \ t.yes ⊆ M := Finset.sdiff_subset
      have hi := hM.1.1
      exact matchesInjective_mono hsub hi
    · have h := hM.1.2.1
      intro b hb
      obtain ⟨a, ha⟩ := h b
      use a
      rw [Finset.mem_sdiff]
      constructor
      · exact ha
      · rw [freeRights, Finset.mem_filter] at hb
        apply hb.2
    · have h := hM.1.2.2
      intro a ha
      obtain ⟨b, hb⟩ := h a
      use b
      rw [Finset.mem_sdiff]
      constructor
      · exact hb
      · rw [freeLefts, Finset.mem_filter] at ha
        apply ha.2
    · ext p
      rw [Finset.mem_union, Finset.mem_sdiff]
      tauto


-- args: pos_matches,
def partialSols : List (Fin l × Finset (Fin r)) → Finset (Fin r) → Finset (Matches l r)
  | [], _ => {∅}
  | (a, D) :: rest, used =>
      (D \ used).biUnion fun b =>
        (partialSols rest (insert b used)).image (insert (a, b))

theorem mem_partialSols {dom : List (Fin l × Finset (Fin r))} {used : Finset (Fin r)}
    {M : Matches l r} (hnd : (dom.map Prod.fst).Nodup) :
    M ∈ partialSols dom used ↔
      (∀ p ∈ M, ∃ D, (p.1, D) ∈ dom ∧ p.2 ∈ D ∧ p.2 ∉ used) ∧
      (∀ a D, (a, D) ∈ dom → ∃ b, (a, b) ∈ M) ∧
      matchesInjective M ∧
      (∀ a b b', (a, b) ∈ M → (a, b') ∈ M → b = b') := by sorry

def allowedRights (t : State l r) (a : Fin l) : Finset (Fin r) :=
  (freeRights t).filter fun j => (a, j) ∉ t.no

def stage1 (t : State l r) : Finset (Matches l r) :=
  partialSols (((freeLefts t).sort (· ≤ ·)).map fun a => (a, allowedRights t a)) ∅

def extendTwoStage (t : State l r) : Finset (Matches l r) :=
  (stage1 t).biUnion (fun P => completions ⟨t.yes ∪ P, t.no⟩)


theorem extendTwoStage_eq_ext (t : State l r) : extendTwoStage t = t.ext := by
  sorry


end Extend

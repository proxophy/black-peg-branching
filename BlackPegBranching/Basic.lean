
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! Definitons of pairs, nights, matchings and states and basic lemmas about them-/

variable {l r : ℕ}

namespace Basic

-- todo: extra rules e.g. double matches

abbrev Pair (l r : ℕ) := Fin l × Fin r
abbrev Matches (l r : ℕ) := Finset (Pair l r)


structure Night (l r : ℕ) where
  guess : Matches l r
  lights : ℕ

def lights (g h : Matches l r) : ℕ :=
  (g ∩ h).card


def matchesInjective (M : Matches l r) : Prop :=   -- each right has at most one left
  ∀ i j : Fin l, ∀ k : Fin r, (i, k) ∈ M → (j, k) ∈ M → i = j

instance : DecidablePred (matchesInjective (l := l) (r := r)) := by
  unfold matchesInjective; infer_instance

def IsComplete (M : Matches l r) : Prop :=
  matchesInjective M ∧ (∀ j : Fin r, ∃ i, (i, j) ∈ M) ∧ ∀ i : Fin l, ∃ j, (i, j) ∈ M

instance : DecidablePred (IsComplete (l := l) (r := r)) := by
  unfold IsComplete; infer_instance


def allCompleteMatches : Finset (Matches l r) :=
  Finset.univ.filter IsComplete

@[simp] lemma mem_allCompleteMatches {M : Matches l r} :
    M ∈ allCompleteMatches ↔ IsComplete M := by
  simp [allCompleteMatches]


lemma completeMatchesCover {M : Matches l r}
  (hM : M ∈ allCompleteMatches) :
  ∀ i : Fin l, ∃ j : Fin r, (i, j) ∈ M := by
  intro i
  simp only [allCompleteMatches, Finset.mem_filter, IsComplete, matchesInjective] at hM
  obtain ⟨hm1, ⟨hm2, ⟨hm3, hm4⟩⟩⟩ := hM
  exact hm4 i


lemma completeMatchesInjective {M : Matches l r}
  (hM : M ∈ allCompleteMatches) :
  ∀ i j: Fin l, ∀ k : Fin r, (i, k) ∈ M → (j, k) ∈ M → i = j := by
  intro i j
  simp only [allCompleteMatches, IsComplete, Finset.mem_filter, matchesInjective] at hM
  obtain ⟨hm1, ⟨hm2, ⟨hm3, hm4⟩⟩⟩ := hM
  exact hm2 i j

lemma IsComplete.card_eq {M : Matches l r} (hM : IsComplete M) : M.card = r := by
  -- snd is injective on M (matchesInjective) and surjective onto Fin r (hM.2.1)
  rw [IsComplete, matchesInjective] at hM
  apply Nat.le_antisymm
  · suffices h' : M.card ≤ (Finset.univ : Finset (Fin r)).card by
      trans (Finset.univ : Finset (Fin r)).card
      · exact h'
      · exact card_finset_fin_le Finset.univ
    apply Finset.card_le_card_of_injOn (f := Prod.snd)
    · simp
    · intro ⟨i, k⟩ hp ⟨j, k'⟩ hq hk
      simp only at hk
      rw [← hk] at ⊢ hq
      simp only [Prod.mk.injEq, and_true]
      rw [Finset.mem_coe] at hp hq
      apply hM.1 i j k hp hq
  · have hr: r = (Finset.univ : Finset (Fin r)).card := by
      rw [Finset.card_fin]
    suffices h' : (Finset.univ : Finset (Fin r)).card ≤ M.card by
      trans (Finset.univ : Finset (Fin r)).card
      · exact Nat.le_of_eq hr
      · exact h'
    have hsub : (Finset.univ : Finset (Fin r)) ⊆ M.image Prod.snd := by
      intro j hj
      have hp := hM.2.1 j
      simp only [Finset.mem_image, Prod.exists, exists_eq_right]
      exact hp
    have h2 : (M.image Prod.snd).card ≤ M.card := by
      exact Finset.card_image_le
    apply Finset.card_le_card at hsub
    trans (M.image Prod.snd).card
    · exact hsub
    · exact h2

instance (M : Matches l r) : Decidable (matchesInjective M) := by
  unfold matchesInjective
  infer_instance

def consistent (nights : List (Night l r)) (g : Matches l r) : Prop :=
  ∀ N ∈ nights, lights N.guess g = N.lights

instance (nights : List (Night l r)) : DecidablePred (consistent nights) :=
  fun σ => by unfold consistent; infer_instance

structure State (l r : ℕ) where
  yes : Finset (Pair l r)
  no : Finset (Pair l r)
  deriving DecidableEq

def State.ext (s : State l r) : Finset (Matches l r) :=
  allCompleteMatches.filter fun M =>
    (∀ p ∈ s.yes, p ∈ M ) ∧ ∀ p ∈ s.no,  p ∉ M

lemma mem_ext_iff {s : State l r} {M : Matches l r} :
    M ∈ s.ext ↔ IsComplete M ∧ s.yes ⊆ M ∧ Disjoint s.no M := by
  constructor
  · intro hM
    rw [State.ext, Finset.mem_filter, mem_allCompleteMatches] at hM
    refine ⟨?_, ?_, ?_⟩
    · exact hM.1
    · intro p hp
      exact hM.2.1 p hp
    · rw [Finset.disjoint_left]
      intro p hp
      exact hM.2.2 p hp
  · intro hm
    rw [State.ext, Finset.mem_filter, mem_allCompleteMatches]
    refine ⟨?_, ?_, ?_⟩
    · exact hm.1
    · intro p hp
      exact hm.2.1 hp
    · intro p hp
      rw [Finset.disjoint_left] at hm
      exact hm.2.2 hp

lemma ext_disjoint {s : State l r} (hd : ¬ Disjoint s.yes s.no) : s.ext = ∅ := by
  rw [Finset.disjoint_iff_inter_eq_empty] at hd
  have hx: ∃x : Pair l r, x ∈ s.yes ∩ s.no := by
    refine Finset.nonempty_def.mp ?_
    simp only [Finset.ne_empty_iff_nonempty] at hd
    exact hd
  by_contra hc
  have hM: ∃M : Matches l r, M ∈ s.ext := by
    simp only [ne_eq, Finset.ne_empty_iff_nonempty] at hc
    exact Finset.nonempty_def.mp hc
  simp only [Finset.mem_inter] at hx
  obtain ⟨x, hx1, hx2⟩ := hx
  obtain ⟨M, hM⟩ := hM
  unfold State.ext at hM
  rw [Finset.mem_filter] at hM
  apply hM.2.1 at hx1
  apply hM.2.2 at hx2
  contradiction

lemma ext_subset {s t : State l r} {M : Matches l r} (hy : s.yes ⊆ t.yes) (hn : s.no ⊆ t.no) :
  M ∈ t.ext → M ∈ s.ext := by
  intro hM
  rw [State.ext, Finset.mem_filter] at ⊢ hM
  refine ⟨?_, ?_, ?_⟩
  · exact hM.1
  · intro p hp
    apply hy at hp
    exact hM.2.1 p hp
  · intro p hp
    apply hn at hp
    exact hM.2.2 p hp

lemma ext_mem_matches {s : State l r} {M : Matches l r} {p : Pair l r} (hMs : M ∈ s.ext) :
  p ∈ s.yes → p ∈ M := by
  intro hp
  rw [State.ext, Finset.mem_filter] at hMs
  exact hMs.2.1 p hp

def free (s : State l r) (g : Matches l r) : Finset (Pair l r) :=
  g \ (s.yes ∪ s.no)

lemma free_subset (s : State l r) (g : Matches l r) :
  free s g ⊆ g := by
  simp only [free, sdiff_le_iff, Finset.union_assoc]
  intro p hp
  simp only [Finset.mem_union]
  right
  right
  exact hp


def isect (s : State l r) (g : Matches l r) : ℕ  :=
  (g ∩ s.yes).card

def branch (s : State l r) (fr C : Finset (Pair l r)) : State l r :=
  ⟨s.yes ∪ C, s.no ∪ (fr \ C)⟩


lemma lights_eq {s : State l r} (M : Matches l r) {g : Matches l r} (hM : g ∈ s.ext) :
  lights M g = isect s M + ((free s M) ∩ g).card := by
  simp only [lights, isect]
  have hno : ∀ q ∈ s.no, q ∉ g := by
    have := (Finset.mem_filter.mp hM).2
    exact this.2
  have hsplit : M ∩ g = (M ∩ s.yes) ∪ (free s M ∩ g) := by
    ext p
    constructor
    · intro hp
      rw [free, Finset.mem_union, Finset.mem_inter]
      rw [Finset.mem_inter] at hp
      by_cases hy: p ∈ s.yes
      · left
        exact ⟨hp.1, hy⟩
      · right
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
        constructor
        · constructor
          · exact hp.1
          · constructor
            · exact hy
            · by_contra hc
              apply hno at hc
              have:= hp.2
              contradiction
        · exact hp.2
    · intro hp
      simp only [Finset.mem_union, Finset.mem_inter] at hp
      rw [State.ext, Finset.mem_filter] at hM
      rw [Finset.mem_inter]
      rcases hp with (h1 | h2)
      · constructor
        · exact h1.1
        · apply hM.2.1
          exact h1.2
      · rw [free, Finset.mem_sdiff] at h2
        exact ⟨h2.1.1, h2.2⟩
  rw [hsplit]
  have hdisj : Disjoint (M ∩ s.yes) (free s M ∩ g) := by
    rw [Finset.disjoint_left]
    intro p hp
    simp only [free]
    by_contra hc
    rw [Finset.mem_inter] at hp
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at hc
    have h1 := hp.2
    have h2 := hc.1.2.1
    contradiction
  apply Finset.card_union_of_disjoint
  exact hdisj

lemma branch_ext (s : State l r) {fr C : Finset (Pair l r)} (hC : C ⊆ fr) :
  (branch s fr C).ext = s.ext.filter (fun g => fr ∩ g = C) := by
  ext g
  simp only [State.ext]
  constructor
  · intro hg
    simp only [Prod.forall, Finset.mem_filter, mem_allCompleteMatches] at hg ⊢
    obtain ⟨h1, ⟨h2, h3⟩⟩ := hg
    simp only [branch, Finset.mem_union, Finset.mem_sdiff] at h2 h3
    constructor
    · constructor
      · exact h1
      · constructor
        · intro a b ha
          apply h2
          left
          exact ha
        · intro a b hab
          apply h3
          left
          exact hab
    · ext x
      constructor
      · intro hx
        rw [Finset.mem_inter] at hx
        by_contra hc
        have hng: x ∉ g := by
          apply h3
          right
          exact ⟨hx.1, hc⟩
        have hg := hx.2
        contradiction
      · intro hx
        rw [Finset.mem_inter]
        constructor
        · exact Finset.mem_of_subset hC hx
        · apply h2
          right
          exact hx
  · intro hg
    simp only [Prod.forall, Finset.mem_filter, mem_allCompleteMatches] at hg ⊢
    obtain ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩ := hg
    rw [IsComplete] at h1
    constructor
    · exact h1
    · simp only [branch]
      constructor
      · intro a b hab
        rw [Finset.mem_union] at hab
        rcases hab with (hab | hab)
        · exact h2 a b hab
        · have hinj := h1.1
          rw [← h4, Finset.mem_inter] at hab
          exact hab.2
      · intro a b hab
        rw [Finset.mem_union] at hab
        rcases hab with (hab | hab)
        · exact h3 a b hab
        · rw [← h4] at hab
          simp only [sdiff_inf_self_left, Finset.mem_sdiff] at hab
          exact hab.2

@[simp] lemma branch_yes (s : State l r) (fr C : Finset (Pair l r)) :
    (branch s fr C).yes = s.yes ∪ C := rfl

@[simp] lemma branch_no (s : State l r) (fr C : Finset (Pair l r)) :
    (branch s fr C).no = s.no ∪ (fr \ C) := rfl

@[simp] lemma mem_free {s : State l r} {g : Matches l r} {p : Pair l r} :
    p ∈ free s g ↔ p ∈ g ∧ p ∉ s.yes ∧ p ∉ s.no := by
  simp [free, not_or]





end Basic

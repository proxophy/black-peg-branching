
import BlackPegBranching.Basic

/-! Definitions of the combos function and lemmas and theorems about it -/

open Basic
namespace Combos

variable {l r : ℕ}

def combos (s : State l r) (N : Night l r) : Finset (State l r) :=
  if isect s N.guess ≤ N.lights then
    ((free s N.guess).powersetCard (N.lights - isect s N.guess)).image
      (branch s (free s N.guess))
  else ∅


theorem combos_disjoint (s : State l r) (N : Night l r) :
  Set.PairwiseDisjoint (↑(combos s N) : Set (State l r)) State.ext := by
  unfold combos
  split_ifs with h
  · intro t1 ht1 t2 ht2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hG hG'
    rw [Finset.mem_coe, Finset.mem_image] at ht1 ht2
    obtain ⟨a1, ha1, rfl⟩ := ht1
    obtain ⟨a2, ha2, rfl⟩ := ht2
    rw [branch_ext s (Finset.mem_powersetCard.mp ha1).1, Finset.mem_filter] at hG
    rw [branch_ext s (Finset.mem_powersetCard.mp ha2).1, Finset.mem_filter] at hG'
    have h12 : a1 = a2 := hG.2.symm.trans hG'.2
    exact hne (by rw [h12])
  · simp

lemma combos_shape
  {s : State l r} {N : Night l r} {y : State l r}
  (hy : y ∈ combos s N) :
  ∃ a, a ⊆ free s N.guess ∧
    a.card = N.lights - isect s N.guess ∧
    y = branch s (free s N.guess) a := by
  unfold combos at hy
  split_ifs at hy
  · rw [Finset.mem_image] at hy
    obtain ⟨a, ⟨ha, hb⟩⟩ := hy
    rw [Finset.mem_powersetCard] at ha
    use a
    refine ⟨ ?_, ?_, ?_⟩
    · exact ha.1
    · exact ha.2
    · symm
      exact hb
  · simp at hy

lemma combos_empty {s : State l r} {N : Night l r} (h : ¬isect s N.guess ≤ N.lights) :
  combos s N = ∅ := by
  unfold combos
  simp [h]

theorem combos_correct (s : State l r) (N : Night l r) :
    s.ext.filter (fun M => lights N.guess M = N.lights) =
      (combos s N).biUnion State.ext := by
  by_cases h : isect s N.guess ≤ N.lights
  · ext g
    constructor
    · intro hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_biUnion]
      refine ⟨branch s (free s N.guess)
        ((free s N.guess) ∩ g), ?_, ?_⟩
      · unfold combos
        simp only [h, ↓reduceIte]
        apply Finset.mem_image_of_mem
        rw [Finset.mem_powersetCard]
        constructor
        · exact Finset.inter_subset_left
        · rw [lights_eq N.guess hg.1] at hg
          omega
      · have hsub : free s N.guess ∩ g ⊆ free s N.guess :=
          Finset.inter_subset_left
        rw [branch_ext (hC := hsub), Finset.mem_filter]
        exact ⟨hg.1, rfl⟩
    · intro hg
      rw [Finset.mem_filter]
      rw [Finset.mem_biUnion] at hg
      obtain ⟨y, hy, hgy⟩ := hg
      obtain ⟨a, ha_sub, ha_card, rfl⟩ :=
        combos_shape hy
      rw [branch_ext (hC := ha_sub)] at hgy
      rw [Finset.mem_filter] at hgy
      constructor
      · exact hgy.1
      · rw [lights_eq (hM := hgy.1)]
        rw [hgy.2]
        omega
  · unfold combos
    simp only [h, ↓reduceIte]
    rw [Finset.biUnion_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨hg1, hl⟩ := Finset.mem_filter.mp hg
    rw [lights_eq N.guess hg1] at hl
    omega


lemma combos_mem (s : State l r) (N : Night l r) (M : Matches l r) :
  (M ∈ s.ext ∧ lights N.guess M = N.lights) ↔ ∃ t ∈ combos s N, M ∈ t.ext := by
  have h := Finset.ext_iff.mp (combos_correct s N) M
  simpa only [Finset.mem_filter, Finset.mem_biUnion] using h


lemma combos_yes {s t : State l r} {N : Night l r} {p : Pair l r}
  (hy : t ∈ combos s N) (hp : p ∈ t.yes) : p ∈ N.guess ∨ p ∈ s.yes := by
  apply combos_shape at hy
  obtain ⟨a, ha⟩ := hy
  rw [ha.2.2] at hp
  simp only [branch, free, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact Or.inr hp
  · apply ha.1 at hp
    rw [free, Finset.mem_sdiff] at hp
    exact Or.inl hp.1

lemma combos_no {s t : State l r} {N : Night l r} {p : Pair l r}
  (hy : t ∈ combos s N) (hp : p ∈ t.no) : p ∈ N.guess ∨ p ∈ s.no := by
  apply combos_shape at hy
  obtain ⟨a, ha⟩ := hy
  rw [ha.2.2] at hp
  simp only [branch, free, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact Or.inr hp
  · simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hp
    exact Or.inl hp.1.1

lemma combos_yes_no_cover
  {s : State l r} {N : Night l r} {y : State l r}
  (hy : y ∈ combos s N) :
  N.guess ⊆ y.yes ∪ y.no := by
  obtain ⟨a, ha1, ha2, ha3⟩ := combos_shape hy
  intro p hp'
  rw [ha3]
  simp only [branch_yes, branch_no, Finset.union_assoc, Finset.mem_union, Finset.mem_sdiff,
    mem_free]
  by_cases hs : p ∈ s.yes ∪ s.no
  · rcases Finset.mem_union.mp hs with hy | hn
    · exact Or.inl hy
    · exact Or.inr (Or.inr (Or.inl hn))
  · have hfree : p ∈ free s N.guess := by
      rw [mem_free]
      simp only [Finset.mem_union, not_or] at hs
      exact ⟨hp', hs⟩
    rw [mem_free] at hfree
    by_cases hpa : p ∈ a
    · exact Or.inr (Or.inl hpa)
    · exact Or.inr (Or.inr (Or.inr ⟨hfree, hpa⟩))



lemma combos_lights {s t : State l r} {N : Night l r} (ht : t ∈ combos s N) :
  lights N.guess t.yes = N.lights :=  by
  obtain ⟨a, ha1, ha2, ha3⟩ := combos_shape ht
  by_cases h: isect s N.guess ≤ N.lights
  · rw [ha3, branch_yes]
    simp only [lights]
    rw [Finset.inter_union_distrib_left]
    have hsub : a ⊆ N.guess := by
      intro p hp
      have hp' := ha1 hp
      rw [mem_free] at hp'
      exact hp'.1
    have hdisj : Disjoint (N.guess ∩ s.yes) (N.guess ∩ a) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hp1' := Finset.mem_inter.mp hp1
      have hp2' := Finset.mem_inter.mp hp2
      have hp := ha1 hp2'.2
      simp only [free, Finset.mem_sdiff, Finset.mem_union] at hp
      simp only [not_or] at hp
      exact hp.2.1 hp1'.2
    rw [Finset.card_union_of_disjoint hdisj]
    rw [Finset.inter_eq_right.mpr hsub]
    rw [ha2]
    unfold isect at ⊢ h
    omega
  · simp [combos_empty h] at ht


end Combos

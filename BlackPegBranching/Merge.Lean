import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Pairwise.Basic
import BlackPegBranching.Basic
import BlackPegBranching.Sequential
open Basic

set_option linter.style.header false

variable {l r : ℕ}
variable (h : l ≤ r)

namespace Merge

noncomputable def combos (s : State l r) (N : Night l r) : Finset (State l r) :=
  if isect s N.guess ≤ N.lights then
    ((free s N.guess).powersetCard (N.lights - isect s N.guess)).image
      (branch s (free s N.guess))
      -- (fun m => ⟨s.yes ∪ m, s.no ∪ (free s N.guess \ m)⟩) <-> branch s (free s N.guess) m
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
    rw [branch_ext s _ _ (Finset.mem_powersetCard.mp ha1).1, Finset.mem_filter] at hG
    rw [branch_ext s _ _ (Finset.mem_powersetCard.mp ha2).1, Finset.mem_filter] at hG'
    have h12 : a1 = a2 := hG.2.symm.trans hG'.2
    exact hne (by rw [h12])
  · simp

lemma combos_shape
  (s : State l r) (N : Night l r) (y : State l r)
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

lemma combos_empty (s : State l r) (N : Night l r) (h : ¬isect s N.guess ≤ N.lights):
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
        · rw [lights_eq s N.guess g hg.1] at hg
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
        combos_shape s N y hy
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
    rw [lights_eq s N.guess g hg1] at hl
    omega


lemma combos_mem (s : State l r) (N : Night l r) (M : Matches l r) :
  (M ∈ s.ext ∧ lights N.guess M = N.lights) ↔ ∃ t ∈ combos s N, M ∈ t.ext := by
  have h := Finset.ext_iff.mp (combos_correct s N) M
  simpa only [Finset.mem_filter, Finset.mem_biUnion] using h




lemma combos_yes_no_cover
    (s : State l r) (N : Night l r) (y : State l r)
    (hy : y ∈ combos s N) :
    N.guess ⊆ y.yes ∪ y.no := by
    obtain ⟨a, ha1, ha2, ha3⟩ := combos_shape (hy := hy)
    intro p hp'
    rw [branch, free] at ha3
    simp only [ha3, Finset.union_assoc]
    by_cases hs : p ∈ s.yes ∪ s.no
    · rcases Finset.mem_union.mp hs with hy | hn
      <;> simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
      · exact Or.inl hy
      · exact Or.inr (Or.inr (Or.inl hn))
    · have hfree : p ∈ free s N.guess := by
        simp only [free, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨hp', by simpa [Finset.mem_union] using hs⟩
      by_cases hpa : p ∈ a
      <;> simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
      · exact Or.inr (Or.inl hpa)
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hp', by
          simpa [Finset.mem_union] using hs⟩, hpa⟩))



lemma combos_lights (s t : State l r) (N : Night l r) (ht : t ∈ combos s N) :
  lights N.guess t.yes = N.lights :=  by
  obtain ⟨a, ha1, ha2, ha3⟩ := combos_shape (hy := ht)
  by_cases h: isect s N.guess ≤ N.lights
  · rw [ha3]
    simp only [lights, branch, free]
    rw [Finset.inter_union_distrib_left]
    have hsub : a ⊆ N.guess := by
      intro p hp
      have hp' := ha1 hp
      simp only [free, Finset.mem_sdiff] at hp'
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
  · simp [combos_empty (h := h)] at ht



def merge (l1 l2 : Finset (State l r)) : Finset (State l r) :=
  ((l1 ×ˢ l2).image fun (x, y) => (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r))
    |>.filter (fun x => matchesInjective x.yes ∧ ∀ p ∈ x.yes, p ∉ x.no)


lemma merge_cross_disjoint
    (x y t : State l r)
    (hxy : t = ⟨x.yes ∪ y.yes, x.no ∪ y.no⟩)
    (h : ∀ p ∈ t.yes, p ∉ t.no) :
    Disjoint x.yes y.no := by
  rw [Finset.disjoint_left]
  intro p hx hy
  apply h p
  · rw [hxy]
    simp [hx]
  · rw [hxy]
    simp [hy]

lemma merge_mem_iff
    (t : State l r) (A B : Finset (State l r)) :
    t ∈ merge A B ↔
      ∃ x ∈ A, ∃ y ∈ B,
        t = ⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ ∧
        matchesInjective t.yes ∧
        ∀ p ∈ t.yes, p ∉ t.no := by
  sorry

structure Inv (s : State l r) (done : List (Night l r))
    (t : State l r) : Prop where
  yes_mono : s.yes ⊆ t.yes
  no_mono : s.no ⊆ t.no
  disjoint : Disjoint t.yes t.no
  nights :
    ∀ N ∈ done,
      N.guess ⊆ t.yes ∪ t.no ∧
      (N.guess ∩ t.yes).card = N.lights

-- https://chatgpt.com/s/t_6b25a3b805d081919093d9f499b1a2fe

lemma merge_inv (s : State l r) (done : List (Night l r)) (N : Night l r)
    (A : Finset (State l r)) (hA : ∀ x ∈ A, Inv s done x) :
    ∀ t ∈ merge A (combos s N), Inv s (done ++ [N]) t := by
  intro t ht
  rw [merge, Finset.mem_filter, Finset.mem_image] at ht
  -- todo: clean up ugly obtains
  obtain ⟨⟨⟨x,y⟩, hxy1, ht ⟩,hi, hp ⟩ := ht
  simp only [Finset.mem_product] at hxy1 ht
  simp only [← ht]
  obtain ⟨hxa, hcombos⟩ := hxy1
  apply hA at hxa
  refine {
    yes_mono := ?_
    no_mono := ?_
    disjoint := ?_
    nights := ?_
  }
  · intro p hp
    rw [Finset.mem_union]
    left
    exact hxa.yes_mono hp
  · intro p hp
    rw [Finset.mem_union]
    left
    exact hxa.no_mono hp
  · simp only [disjoint_sup_right, disjoint_sup_left]
    have := hxa.disjoint
    refine ⟨⟨ ?_, ?_⟩, ?_, ?_⟩
    · exact  hxa.disjoint
    · #check merge_cross_disjoint
      apply merge_cross_disjoint y x t
      · rw [Finset.union_comm y.yes x.yes, Finset.union_comm y.no x.no]
        exact ht.symm
      · exact hp
    · apply merge_cross_disjoint x y t
      · exact ht.symm
      · exact hp
    · rw [Finset.disjoint_left]
      intro p hpy hpn
      apply hp p
      · rw [← congrArg State.yes ht]
        simp [hpy]
      · rw [← congrArg State.no ht]
        simp [hpn]

  · intro N1 hN1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hN1
    rcases hN1 with h1 | h1
    · -- case of N ∈ done
      apply hxa.nights at h1
      constructor
      · intro p hp
        apply h1.1 at hp
        simp only [Finset.mem_union] at ⊢ hp
        rcases hp with hp | hp
        · left
          left
          exact hp
        · right
          left
          exact hp
      · have hsub : N1.guess ∩ y.yes ⊆ x.yes := by
          intro p hp'
          rw [Finset.mem_inter] at hp'
          have hN := h1.1 hp'.1
          simp only [Finset.mem_union] at hN
          rcases hN with hpx | hpx
          · exact hpx
          · have hty : p ∈ t.yes := by
              rw [← congrArg State.yes ht]
              simp [hp'.2]
            have htn := hp p hty
            have hno : p ∈ t.no := by
              rw [← congrArg State.no ht]
              simp [hpx]
            contradiction
        rw [Finset.inter_union_distrib_left]
        rw [Finset.card_union]
        rw [ h1.2]
        have heq :
          N1.guess ∩ x.yes ∩ (N1.guess ∩ y.yes) =
          N1.guess ∩ y.yes := by
          ext p
          simp only [Finset.mem_inter]
          constructor
          · intro ⟨⟨hpN, hpx⟩, ⟨_, hpy⟩⟩
            exact ⟨hpN, hpy⟩
          · intro ⟨hpN, hpy⟩
            exact ⟨⟨hpN, hsub (Finset.mem_inter.mpr ⟨hpN, hpy⟩)⟩, ⟨hpN, hpy⟩⟩
        rw [heq]
        omega
    · -- case of N = N1
      rw [h1]
      constructor
      · have hcover: N.guess ⊆ y.yes ∪ y.no := by
          exact combos_yes_no_cover (hy := hcombos)
        exact Finset.Subset.trans hcover (by
        intro p hp
        simp only [Finset.mem_union] at hp ⊢
        rcases hp with hy | hn
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inr hn))

      · have hl := combos_lights (ht := hcombos)
        rw [lights] at hl
        -- t: hxy2 hp
        have hcover : N.guess ⊆ y.yes ∪ y.no := combos_yes_no_cover s N y hcombos
        have hdisj : Disjoint x.yes y.no := by
          rw [Finset.disjoint_left]
          intro p hpx hpy
          have hty : p ∈ t.yes := by
            rw [← congrArg State.yes ht]
            simp [hpx]
          have htn : p ∈ t.no := by
            rw [← congrArg State.no ht]
            simp [hpy]
          exact hp p hty htn
        have hsub : N.guess ∩ x.yes ⊆ y.yes := by
          intro p hp'
          have ⟨hpN, hpx⟩ := Finset.mem_inter.mp hp'
          have hcov := hcover hpN
          rcases Finset.mem_union.mp hcov with hy | hn
          · exact hy
          · exact (Finset.disjoint_left.mp hdisj hpx hn).elim
        have heq : N.guess ∩ (x.yes ∪ y.yes) =
          N.guess ∩ y.yes := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hpN, hpx | hpy⟩
            · constructor
              · exact hpN
              · apply hsub
                rw [Finset.mem_inter]
                exact ⟨hpN, hpx⟩
            · exact ⟨hpN, hpy⟩
          · rintro ⟨hpN, hpy⟩
            exact ⟨hpN, Or.inr hpy⟩
        rw [heq]
        exact hl

structure Inv2 (s : State l r) (done : List (Night l r))
    (t : State l r) : Prop where
  yes_mono : s.yes ⊆ t.yes
  no_mono : s.no ⊆ t.no
  disjoint : Disjoint t.yes t.no
  nights :
    ∀ N ∈ done,
      N.guess ⊆ t.yes ∪ t.no ∧
      (N.guess ∩ t.yes).card = N.lights

lemma merge_inv2 (s : State l r) (done : List (Night l r)) (N : Night l r)
    (A : Finset (State l r))
    (hA : ∀ x ∈ A, Inv2 s done x) :
    ∀ t ∈ merge A (combos s N), Inv2 s (done ++ [N]) t := by sorry

#check combos_lights

#check Finset.mem_image_of_mem

lemma foldl_inv (s : State l r) (nights done : List (Night l r))
  (A : Finset (State l r)) (hA : ∀ x ∈ A, Inv s done x) :
  ∀ t ∈ nights.foldl (fun acc N => merge acc (combos s N)) A, Inv s (done ++ nights) t := by
  induction nights generalizing A done with
  | nil => sorry
  | cons N ns ih => sorry


noncomputable def generatePartialSolutions (nights : List (Night l r)) (s : State l r) :
    Finset (State l r) :=
  nights.foldl (fun acc N => merge acc (combos s N)) {s}


theorem generatePartialSolutions_sound (nights : List (Night l r)) (s t : State l r) :
  t ∈ generatePartialSolutions nights s -> consistent nights t.yes := by
  induction nights with
  | nil => sorry
  | cons N ns ih => sorry

-- soundness: every completion of a leaf is consistent
theorem generatePartialSolutions_leafs_sound (nights : List (Night l r)) (s t : State l r)
  (M : Matches l r) :
    t ∈ generatePartialSolutions nights s → M ∈ t.ext → consistent nights M := by
    sorry

-- completeness: every consistent completion of s lies in some leaf
theorem generatePartialSolutions_complete (nights : List (Night l r)) (s : State l r)
    (M : Matches l r) :
    M ∈ s.ext → consistent nights M →
      ∃ t ∈ generatePartialSolutions nights s, M ∈ t.ext := by
      sorry

-- todo disjointedness and counting

end Merge

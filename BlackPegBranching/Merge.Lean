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


theorem combos_correct (s : State l r) (N : Night l r) :
  s.ext.filter (fun M => lights N.guess M = N.lights) =
    (combos s N).biUnion State.ext :=  by
  unfold combos
  split_ifs with h
  · ext g
    constructor
    · intro hg
      rw [Finset.mem_filter] at hg
      refine Finset.mem_biUnion.mpr ?_
      use branch s (free s N.guess) ((free s N.guess) ∩ g)
      constructor
      · apply Finset.mem_image_of_mem
        rw [Finset.mem_powersetCard]
        constructor
        · exact Finset.inter_subset_left
        · rw [lights_eq s N.guess g hg.1] at hg
          omega
      · have: free s N.guess ∩ g ⊆ free s N.guess := by
          exact Finset.inter_subset_left
        rw [branch_ext (hC := this), Finset.mem_filter]
        exact ⟨hg.1, rfl⟩
    · intro hg
      rw [Finset.mem_filter]
      rw [Finset.mem_biUnion] at hg
      have ⟨t, ht1, ht2⟩ := hg
      rw [Finset.mem_image] at ht1
      have ⟨a, ha1, ha2⟩ := ht1
      have hmc  := Finset.mem_powersetCard.mp ha1
      rw [← ha2, branch_ext (hC := hmc.1)] at ht2
      rw [Finset.mem_filter] at ht2
      constructor
      · exact ht2.1
      · rw [lights_eq (hM := ht2.1)]
        rw [ht2.2]
        omega
  · rw [Finset.biUnion_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨hg1, hl⟩ := Finset.mem_filter.mp hg
    rw [lights_eq s N.guess g hg1] at hl
    omega


lemma combos_mem (s : State l r) (N : Night l r) (M : Matches l r) :
  (M ∈ s.ext ∧ lights N.guess M = N.lights) ↔ ∃ t ∈ combos s N, M ∈ t.ext := by
  have h := Finset.ext_iff.mp (combos_correct s N) M
  simpa only [Finset.mem_filter, Finset.mem_biUnion] using h

def merge (l1 l2 : Finset (State l r)) : Finset (State l r) :=
  ((l1 ×ˢ l2).image fun (x, y) => (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r))
    |>.filter (fun x => matchesInjective x.yes ∧ ∀ p ∈ x.yes, p ∉ x.no)


def Inv (s : State l r) (done : List (Night l r)) (t : State l r) : Prop :=
  s.yes ⊆ t.yes ∧ s.no ⊆ t.no ∧ Disjoint t.yes t.no ∧
  ∀ N ∈ done, N.guess ⊆ t.yes ∪ t.no ∧ (N.guess ∩ t.yes).card = N.lights

lemma merge_inv (s : State l r) (done : List (Night l r)) (N : Night l r)
    (A : Finset (State l r)) (hA : ∀ x ∈ A, Inv s done x) :
    ∀ t ∈ merge A (combos s N), Inv s (done ++ [N]) t := by
  intro t ht
  -- obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := ... -- unpack merge (image of the product, then filter)
  sorry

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

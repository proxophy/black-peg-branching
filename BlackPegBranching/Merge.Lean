import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Pairwise.Basic
import BlackPegBranching.Basic
import BlackPegBranching.Combos

open Basic
open Combos

set_option linter.style.header false

variable {l r : ℕ}
namespace Merge

def merge (l1 l2 : Finset (State l r)) : Finset (State l r) :=
  ((l1 ×ˢ l2).image fun (x, y) => (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r))
    |>.filter (fun x => matchesInjective x.yes ∧ ∀ p ∈ x.yes, p ∉ x.no)


lemma merge_cross_disjoint (x y : State l r)
    (hd : ∀ p ∈ x.yes ∪ y.yes, p ∉ x.no ∪ y.no) :
    Disjoint x.yes y.no := by
  rw [Finset.disjoint_left]
  intro p hx hy
  exact hd p (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)


lemma merge_mem_iff
    (t : State l r) (A B : Finset (State l r)) :
    t ∈ merge A B ↔
      ∃ x ∈ A, ∃ y ∈ B,
        t = ⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ ∧
        matchesInjective t.yes ∧
        ∀ p ∈ t.yes, p ∉ t.no := by
  simp only [merge, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨x, y, ⟨hx, hy⟩, rfl⟩, hinj, hd⟩
    exact ⟨x, hx, y, hy, rfl, hinj, hd⟩
  · rintro ⟨x, hx, y, hy, rfl, hinj, hd⟩
    exact ⟨⟨x, y, ⟨hx, hy⟩, rfl⟩, hinj, hd⟩

structure Inv (s : State l r) (done : List (Night l r))
    (t : State l r) : Prop where
  yes_mono : s.yes ⊆ t.yes
  no_mono : s.no ⊆ t.no
  disjoint : Disjoint t.yes t.no
  nights :
    ∀ N ∈ done,
      N.guess ⊆ t.yes ∪ t.no ∧
      (N.guess ∩ t.yes).card = N.lights


lemma inter_union_of_cover {α : Type*} [DecidableEq α] {G A B C D : Finset α}
  (hN : G ⊆ A ∪ C) (hd : ∀ p ∈ A ∪ B, p ∉ C ∪ D) :
    G ∩ (A ∪ B) = G ∩ A := by
  have hsub : G ∩ B ⊆ A := by
    intro p hp'
    obtain ⟨hpN, hpy⟩ := Finset.mem_inter.mp hp'
    rcases Finset.mem_union.mp (hN hpN) with hx | hn
    · exact hx
    · exact absurd (Finset.mem_union_left _ hn) (hd p (Finset.mem_union_right _ hpy))
  ext p
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hpN, hpx | hpy⟩
    · exact ⟨hpN, hpx⟩
    · exact ⟨hpN, hsub (Finset.mem_inter.mpr ⟨hpN, hpy⟩)⟩
  · rintro ⟨hpN, hpx⟩
    exact ⟨hpN, Or.inl hpx⟩


lemma merge_inv (s : State l r) (done : List (Night l r)) (N : Night l r)
    (A : Finset (State l r)) (hA : ∀ x ∈ A, Inv s done x) :
    ∀ t ∈ merge A (combos s N), Inv s (done ++ [N]) t := by
  intro t ht
  obtain ⟨x, hx, y, hy, rfl, hinj, hd⟩ := (merge_mem_iff _ _ _).mp ht
  dsimp at hd hinj ⊢
  have hinv := hA x hx
  refine {
    yes_mono := ?_
    no_mono := ?_
    disjoint := ?_
    nights := ?_
  }
  · -- yes_mono
    intro p hp
    rw [Finset.mem_union]
    left
    exact hinv.yes_mono hp
  · -- no_mono
    intro p hp
    rw [Finset.mem_union]
    left
    exact hinv.no_mono hp
  · -- disjoint
    have hdisj := hinv.disjoint
    simp only [disjoint_sup_right, disjoint_sup_left]
    refine ⟨⟨ ?_, ?_⟩, ?_, ?_⟩
    · exact hdisj
    · apply merge_cross_disjoint
      · rw [Finset.union_comm y.yes x.yes, Finset.union_comm y.no x.no]
        exact hd
    · apply merge_cross_disjoint x y
      · exact hd
    · rw [Finset.disjoint_left]
      intro p hpy hpn
      have hp': p ∈ x.yes ∪ y.yes := by
        rw [Finset.mem_union]
        right
        exact hpy
      apply hd at hp'
      simp only [Finset.mem_union, not_or] at hp'
      have := hp'.2
      contradiction
  · -- nights
    intro N1 hN1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hN1
    dsimp
    rcases hN1 with h1 | h1
    · -- case of N ∈ done
      apply hinv.nights at h1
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
      · rw [inter_union_of_cover h1.1 hd]
        exact h1.2
    · -- case of N = N1
      rw [h1]
      constructor
      · have hcover: N.guess ⊆ y.yes ∪ y.no := combos_yes_no_cover (hy := hy)
        exact Finset.Subset.trans hcover (by
        intro p hp
        simp only [Finset.mem_union] at hp ⊢
        rcases hp with hy | hn
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inr hn))
      · have hcover : N.guess ⊆ y.yes ∪ y.no := combos_yes_no_cover s N y hy
        have hd' : ∀ p ∈ y.yes ∪ x.yes, p ∉ y.no ∪ x.no := by
          rw [Finset.union_comm y.yes x.yes, Finset.union_comm y.no x.no]
          exact hd
        rw [Finset.union_comm x.yes y.yes, inter_union_of_cover hcover hd']
        have hl := combos_lights (ht := hy)
        rw [lights] at hl
        exact hl


lemma foldl_inv (s : State l r) (nights done : List (Night l r))
  (A : Finset (State l r)) (hA : ∀ x ∈ A, Inv s done x) :
  ∀ t ∈ nights.foldl (fun acc N => merge acc (combos s N)) A, Inv s (done ++ nights) t := by
  induction nights generalizing A done with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    exact hA
  | cons N ns ih =>
    intro t ht
    specialize ih (done ++ [N]) (merge A (combos s N))
    have hmi : ∀ t ∈ merge A (combos s N), Inv s (done ++ [N]) t := by
      apply merge_inv
      exact hA
    specialize ih hmi
    have hl: done ++ N :: ns = done ++ [N] ++ ns := by
      exact List.append_cons done N ns
    rw [← hl] at ih
    have hf : t ∈ List.foldl (fun acc N ↦ merge acc (combos s N)) (merge A (combos s N)) ns ->
      t ∈ List.foldl (fun acc N ↦ merge acc (combos s N)) A (N :: ns) := by
      intro h
      exact Finset.mem_def.mpr ht
    apply hf at ht
    specialize ih t ht
    exact ih


noncomputable def generatePartialSolutions (nights : List (Night l r)) (s : State l r) :
    Finset (State l r) :=
  nights.foldl (fun acc N => merge acc (combos s N)) {s}


theorem generatePartialSolutions_inv (nights : List (Night l r)) (s t : State l r)
    (hs : Disjoint s.yes s.no) :
    t ∈ generatePartialSolutions nights s → Inv s nights t := by
    sorry

theorem generatePartialSolutions_sound (nights : List (Night l r)) (s t : State l r)
  (hs : Disjoint s.yes s.no):
  t ∈ generatePartialSolutions nights s -> consistent nights t.yes := by
  intro ht
  apply generatePartialSolutions_inv at ht
  · sorry
  · exact hs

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

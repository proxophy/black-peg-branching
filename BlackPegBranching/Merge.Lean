import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Pairwise.Basic
import BlackPegBranching.Basic
import BlackPegBranching.Combos
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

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

lemma merge_singleton (s : State l r) (A : Finset (State l r)) :
  merge {s} A =  Finset.filter
    (fun x => matchesInjective x.yes ∧ ∀ p ∈ x.yes, p ∉ x.no)
    (A.image (fun a => (⟨s.yes ∪ a.yes, s.no ∪ a.no⟩ : State l r)))
   := by
  rw [merge]
  ext x
  simp only [Finset.singleton_product, Prod.forall, Finset.mem_filter, Finset.mem_image,
    Finset.mem_map, Function.Embedding.sectR_apply, exists_exists_and_eq_and]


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

@[simp] lemma generatePartialSolutions_nil (s : State l r) :
  generatePartialSolutions [] s = {s} := by
  unfold generatePartialSolutions
  rw [List.foldl_nil]



theorem generatePartialSolutions_inv (nights : List (Night l r)) (s t : State l r)
    (hs : Disjoint s.yes s.no) :
    t ∈ generatePartialSolutions nights s → Inv s nights t := by
    unfold generatePartialSolutions
    intro ht
    have hdone : ∀ x ∈ ({s} : Finset (State l r)), Inv s [] x := by
      simp only [Finset.mem_singleton, forall_eq]
      exact {
        yes_mono := by rfl
        no_mono := by rfl
        disjoint := hs
        nights := by simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
      }
    have hfi := foldl_inv s nights [] {s} hdone
    specialize hfi t ht
    simp only [List.nil_append] at hfi
    exact hfi

theorem generatePartialSolutions_sound (nights : List (Night l r)) (s t : State l r)
  (hs : Disjoint s.yes s.no) :
  t ∈ generatePartialSolutions nights s -> consistent nights t.yes := by
  intro ht N hN
  apply generatePartialSolutions_inv (hs:= hs) at ht
  have hn := ht.nights
  rw [lights]
  exact (hn N hN).2


-- soundness: every completion of a leaf is consistent
theorem generatePartialSolutions_leafs_sound (nights : List (Night l r)) (s t : State l r)
  (M : Matches l r) (hs : Disjoint s.yes s.no) :
    t ∈ generatePartialSolutions nights s → M ∈ t.ext → consistent nights M := by
    intro ht hM N hN
    apply generatePartialSolutions_inv (hs:= hs) at ht
    have htdisj := ht.disjoint
    have htnights := ht.nights
    rw [lights]
    have hmnty: N.guess ∩ M = N.guess ∩ t.yes := by
      ext x
      constructor <;> (intro hx; rw [Finset.mem_inter] at hx ⊢ )
      · constructor
        · exact hx.1
        · by_cases hxy : x ∈ t.yes
          · exact hxy
          · have hn := (htnights N hN).1 hx.1
            rw [Finset.mem_union] at hn
            rcases hn with hn | hn
            · contradiction
            · rw [State.ext, Finset.mem_filter] at hM
              apply hM.2.2 at hn
              have := hx.2
              contradiction
      · constructor
        · exact hx.1
        · rw [State.ext, Finset.mem_filter] at hM
          exact hM.2.1 x hx.2
    rw [hmnty]
    exact (htnights N hN).2


-- the combination of night N that M realizes
def leafOf (s : State l r) (M : Matches l r) (N : Night l r) : State l r :=
  branch s (free s N.guess) (free s N.guess ∩ M)

-- the leaf, built by merging these in the same order as the fold
def witness (s : State l r) (M : Matches l r) :
    List (Night l r) → State l r → State l r
  | [], x => x
  | N :: ns, x =>
    witness s M ns ⟨x.yes ∪ (leafOf s M N).yes, x.no ∪ (leafOf s M N).no⟩

lemma leafOf_mem_combos (s : State l r) (N : Night l r) (M : Matches l r)
    (hM : M ∈ s.ext) (hN : lights N.guess M = N.lights) :
    leafOf s M N ∈ combos s N ∧ M ∈ (leafOf s M N).ext := by
  obtain ⟨t, ht, hMt⟩ := (combos_mem s N M).mp ⟨hM, hN⟩
  simp only [leafOf, free, branch, combos, sdiff_inf_self_left]
  constructor
  · split_ifs with h
    · simp only [Finset.mem_image, Finset.mem_powersetCard]
      use N.guess \ (s.yes ∪ s.no) ∩ M
      constructor
      · constructor
        · exact Finset.inter_subset_left
        · have h1 := lights_eq s N.guess M hM
          simp only [free] at h1
          omega
      · simp [branch]
    · simp
      rw [lights_eq (hM := hM)] at hN
      omega
  · rw [State.ext, Finset.mem_filter] at ⊢ hMt
    constructor
    · exact hMt.1
    · constructor
      · intro p hp
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, not_or] at hp
        rcases hp with hp | hp
        · apply ext_mem_matches (hMs := hM)
          exact hp
        · exact hp.2
      · intro p hp
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hp
        rcases hp with hp | hp
        · simp only [combos] at ht
          split_ifs at ht with h
          · simp only [Finset.mem_image, Finset.mem_powersetCard] at ht
            obtain ⟨a, has, hab⟩ := ht
            simp only [branch] at hab
            apply hMt.2.2
            simp only [← hab, Finset.mem_union, Finset.mem_sdiff, mem_free]
            left
            exact hp
          · have h1 := lights_eq s N.guess M hM
            simp only [free] at h1
            omega
        · exact hp.2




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

lemma matchesInjective_mono {A B : Matches l r} (hAB : A ⊆ B)
    (hB : matchesInjective B) : matchesInjective A := by
  intro i j k hi hj
  exact hB i j k (hAB hi) (hAB hj)

#check merge

lemma mem_merge_of_ext {A B : Finset (State l r)} {x y : State l r} {M : Matches l r}
    (hx : x ∈ A) (hy : y ∈ B) (hMx : M ∈ x.ext) (hMy : M ∈ y.ext) :
    (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r) ∈ merge A B ∧
    M ∈ (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r).ext := by
  constructor
  · simp only [merge, Prod.forall, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      State.mk.injEq, Prod.exists, Finset.mem_union, not_or]
    rw [mem_ext_iff] at hMx hMy
    constructor
    · use x
      use y
    · obtain ⟨⟨hMi, hxc⟩, hxym, hxd⟩ := hMx
      obtain ⟨⟨_, hyc⟩, hyym, hyd⟩ := hMy
      constructor
      · apply matchesInjective_mono (A := x.yes ∪ y.yes) (B:= M)
        · exact Finset.union_subset hxym hyym
        · exact hMi
      · intro a b hab
        have hm : (a,b) ∈ M := by
          rcases hab with hab | hab
          · exact hxym hab
          · exact hyym hab
        constructor
        · by_contra hc
          exact absurd hm (Finset.disjoint_left.mp hxd hc)
        · by_contra hc
          exact absurd hm (Finset.disjoint_left.mp hyd hc)
  · rw [mem_ext_iff] at ⊢ hMx hMy
    refine ⟨?_, ?_, ?_⟩
    · exact hMx.1
    · simp only [sup_le_iff]
      exact ⟨hMx.2.1, hMy.2.1⟩
    · simp only [disjoint_sup_left]
      exact ⟨hMx.2.2, hMy.2.2⟩


lemma foldl_complete_witness (s : State l r) (M : Matches l r) (hMs : M ∈ s.ext)
    (nights : List (Night l r)) (hc : consistent nights M)
    (A : Finset (State l r)) (x : State l r) (hx : x ∈ A) (hMx : M ∈ x.ext) :
    witness s M nights x ∈ nights.foldl (fun acc N => merge acc (combos s N)) A ∧
    M ∈ (witness s M nights x).ext := by
  induction nights generalizing A x with
  | nil =>
    simp only [List.foldl_nil, witness]
    exact ⟨hx, hMx⟩
  | cons N ns ih =>
    have hN : lights N.guess M = N.lights := hc N List.mem_cons_self
    have hns: consistent ns M  := fun N' hN' => hc N' (List.mem_cons_of_mem N hN')
    specialize ih hns (merge A (combos s N)) ⟨x.yes ∪ (leafOf s M N).yes, x.no ∪ (leafOf s M N).no⟩
    have hmc := leafOf_mem_combos s N M hMs hN
    have hmme := mem_merge_of_ext hx hmc.1 hMx hmc.2
    have hx': ⟨x.yes ∪ (leafOf s M N).yes, x.no ∪ (leafOf s M N).no⟩
      ∈ merge A (combos s N) := hmme.1
    have hMx' : M ∈ (⟨x.yes ∪ (leafOf s M N).yes,
      x.no ∪ (leafOf s M N).no⟩ : State l r).ext := hmme.2
    specialize ih hx' hMx'
    simp only [List.foldl_cons, witness]
    exact ih

lemma foldl_complete (s : State l r) (M : Matches l r) (hMs : M ∈ s.ext)
    (nights : List (Night l r)) (hc : consistent nights M)
    (A : Finset (State l r)) (hA : ∃ x ∈ A, M ∈ x.ext) :
    ∃ t ∈ nights.foldl (fun acc N => merge acc (combos s N)) A, M ∈ t.ext := by
  obtain ⟨x, hMx⟩ := hA
  use witness s M nights x
  exact foldl_complete_witness (hMs := hMs) (hc := hc) (hx := hMx.1) (hMx := hMx.2)



-- completeness: every consistent completion of s lies in some leaf
theorem generatePartialSolutions_complete (nights : List (Night l r)) (s : State l r)
    (M : Matches l r) :
    M ∈ s.ext → consistent nights M →
      ∃ t ∈ generatePartialSolutions nights s, M ∈ t.ext := by
    intro hM hc
    exact foldl_complete s M hM nights hc {s} ⟨s, Finset.mem_singleton_self s, hM⟩


theorem solve_correct (nights : List (Night l r)) (s : State l r)
  (hs : Disjoint s.yes s.no) :
  Finset.filter (fun M => consistent nights M) s.ext =
    (generatePartialSolutions nights s).biUnion
      (fun t => t.ext) := by
  ext M
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · intro hM
    apply generatePartialSolutions_complete
    · exact hM.1
    · exact hM.2
  · intro hM
    obtain ⟨t, ht, hM⟩ := hM
    constructor
    · apply generatePartialSolutions_inv (hs := hs) at ht
      apply ext_subset s t M ht.yes_mono  ht.no_mono
      exact hM
    · apply generatePartialSolutions_leafs_sound  (t := t) (hs := hs)
      · exact ht
      · exact hM

theorem leaves_disjoint (nights : List (Night l r)) (s : State l r)
    (hs : Disjoint s.yes s.no) :
    Set.PairwiseDisjoint (↑(generatePartialSolutions nights s) : Set (State l r)) State.ext := by
    sorry

theorem card_solutions (nights : List (Night l r)) (s : State l r)
    (hs : Disjoint s.yes s.no) :
    (s.ext.filter (fun M => consistent nights M)).card =
     (∑ t ∈ generatePartialSolutions nights s, t.ext.card) := by
  rw [solve_correct nights s hs]
  exact Finset.card_biUnion (leaves_disjoint nights s hs)

--todo: show generate_complete_solutions t = t.ext

end Merge

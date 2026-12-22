
import BlackPegBranching.Basic
import BlackPegBranching.Combos
import BlackPegBranching.Merge.Defs
import BlackPegBranching.Merge.Sound

/-! Proofing completeness of the merging algorithm -/

variable {l r : ℕ}

open Basic
open Combos

namespace Merge

-- the combination of night N that M realizes
def leafOf (s : State l r) (M : Matches l r) (N : Night l r) : State l r :=
  branch s (free s N.guess) (free s N.guess ∩ M)

-- the leaf, built by merging these in the same order as the fold
def witness (s : State l r) (M : Matches l r) :
    List (Night l r) → State l r → State l r
  | [], x => x
  | N :: ns, x =>
    witness s M ns ⟨x.yes ∪ (leafOf s M N).yes, x.no ∪ (leafOf s M N).no⟩



lemma leafOf_mem_combos {s : State l r} {N : Night l r} {M : Matches l r}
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
        · have h1 := lights_eq N.guess hM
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
        · apply ext_mem_matches hM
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
          · have h1 := lights_eq N.guess hM
            simp only [free] at h1
            omega
        · exact hp.2


lemma matchesInjective_mono {A B : Matches l r} (hAB : A ⊆ B)
    (hB : matchesInjective B) : matchesInjective A := by
  intro i j k hi hj
  exact hB i j k (hAB hi) (hAB hj)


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


lemma foldl_complete_witness {s : State l r} {M : Matches l r} (hMs : M ∈ s.ext)
    {nights : List (Night l r)} (hc : consistent nights M)
    {A : Finset (State l r)} {x : State l r} (hx : x ∈ A) (hMx : M ∈ x.ext) :
    witness s M nights x ∈ nights.foldl (fun acc N => merge acc (combos s N)) A ∧
    M ∈ (witness s M nights x).ext := by
  induction nights generalizing A x with
  | nil =>
    simp only [List.foldl_nil, witness]
    exact ⟨hx, hMx⟩
  | cons N ns ih =>
    have hN : lights N.guess M = N.lights := hc N List.mem_cons_self
    have hns: consistent ns M  := fun N' hN' => hc N' (List.mem_cons_of_mem N hN')
    specialize @ih hns (merge A (combos s N)) ⟨x.yes ∪ (leafOf s M N).yes, x.no ∪ (leafOf s M N).no⟩
    have hmc := leafOf_mem_combos hMs hN
    have hmme := mem_merge_of_ext hx hmc.1 hMx hmc.2
    have hx': ⟨x.yes ∪ (leafOf s M N).yes, x.no ∪ (leafOf s M N).no⟩
      ∈ merge A (combos s N) := hmme.1
    have hMx' : M ∈ (⟨x.yes ∪ (leafOf s M N).yes,
      x.no ∪ (leafOf s M N).no⟩ : State l r).ext := hmme.2
    specialize ih hx' hMx'
    simp only [List.foldl_cons, witness]
    exact ih

lemma foldl_complete {s : State l r} {M : Matches l r} (hMs : M ∈ s.ext)
    {nights : List (Night l r)} (hc : consistent nights M)
    {A : Finset (State l r)} (hA : ∃ x ∈ A, M ∈ x.ext) :
    ∃ t ∈ nights.foldl (fun acc N => merge acc (combos s N)) A, M ∈ t.ext := by
  obtain ⟨x, hMx⟩ := hA
  use witness s M nights x
  exact foldl_complete_witness hMs hc hMx.1 hMx.2



-- completeness: every consistent completion of s lies in some leaf
theorem generatePartialSolutions_complete {nights : List (Night l r)} {s : State l r}
    {M : Matches l r} :
    M ∈ s.ext → consistent nights M →
      ∃ t ∈ generatePartialSolutions nights s, M ∈ t.ext := by
    intro hM hc
    exact foldl_complete (A := {s}) hM hc ⟨s, Finset.mem_singleton_self s, hM⟩

theorem generatePartialSolutions_ext_eq (nights : List (Night l r)) {s : State l r}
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
      apply ext_subset ht.yes_mono ht.no_mono
      exact hM
    · apply generatePartialSolutions_leafs_sound  (t := t) (hs := hs)
      · exact ht
      · exact hM

end Merge

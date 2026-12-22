import BlackPegBranching.Util
import BlackPegBranching.Basic
import BlackPegBranching.Combos
import BlackPegBranching.Merge.Defs

/-! Proofing soundness of the merging algorithm  -/

variable {l r : ℕ}

open Basic
open Combos

namespace Merge
lemma merge_cross_disjoint {x y : State l r}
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



lemma guessUnion_mem (nights : List (Night l r)) (p : Pair l r) :
 (∃ N ∈ nights, p ∈ N.guess) ↔ p ∈ guessUnion nights := by
  -- obtain ⟨N, hn, hpn⟩ := hp
  induction nights with
  | nil =>
    constructor
    · simp
    · simp [guessUnion]
  | cons a as ih =>
    constructor
    · intro hn
      simp only [guessUnion]
      obtain ⟨N, hn, hpn⟩ := hn
      rw [List.mem_cons] at hn
      rw [Finset.mem_union]
      rcases hn with hn | hn
      · rw [ ← hn]
        left
        exact hpn
      · right
        rw [← ih]
        use N
    · intro hn
      simp only [guessUnion] at hn
      rw [Finset.mem_union] at hn
      rcases hn with hn | hn
      · use a
        exact ⟨List.mem_cons_self, hn⟩
      · rw [← ih] at hn
        obtain ⟨N, hn, hpn⟩ := hn
        use N
        exact ⟨List.mem_cons_of_mem a hn, hpn⟩



lemma guessUnion_sub {A B : List (Night l r)} {p : Pair l r} (hAB : ∀ N ∈ A, N ∈ B)
 (hp : p ∈ guessUnion A) : p ∈ guessUnion B
  := by
  cases A with
  | nil =>
    cases B with
    | nil =>
      simp [guessUnion.eq_1] at hp
    | cons b bs =>
      simp [guessUnion.eq_1] at hp
  | cons a as =>
    cases B with
    | nil =>
      specialize hAB a List.mem_cons_self
      simp only [List.not_mem_nil] at hAB
    | cons b bs =>
      rw [← guessUnion_mem] at hp ⊢
      obtain ⟨N, hpn⟩ := hp
      use N
      exact ⟨hAB N hpn.1, hpn.2⟩


structure Inv (s : State l r) (done : List (Night l r))
    (t : State l r) : Prop where
  yes_mono : s.yes ⊆ t.yes
  no_mono : s.no ⊆ t.no
  disjoint : Disjoint t.yes t.no
  nights :
    ∀ N ∈ done,
      N.guess ⊆ t.yes ∪ t.no ∧
      (N.guess ∩ t.yes).card = N.lights
  support : t.yes ∪ t.no ⊆ s.yes ∪ s.no ∪ guessUnion done



lemma merge_inv {s : State l r} {done : List (Night l r)} {N : Night l r}
    {A : Finset (State l r)} (hA : ∀ x ∈ A, Inv s done x) :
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
    support := ?_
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
    · apply merge_cross_disjoint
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
      · have hcover: N.guess ⊆ y.yes ∪ y.no := combos_yes_no_cover hy
        exact Finset.Subset.trans hcover (by
        intro p hp
        simp only [Finset.mem_union] at hp ⊢
        rcases hp with hy | hn
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inr hn))
      · have hcover : N.guess ⊆ y.yes ∪ y.no := combos_yes_no_cover hy
        have hd' : ∀ p ∈ y.yes ∪ x.yes, p ∉ y.no ∪ x.no := by
          rw [Finset.union_comm y.yes x.yes, Finset.union_comm y.no x.no]
          exact hd
        rw [Finset.union_comm x.yes y.yes, inter_union_of_cover hcover hd']
        have hl := combos_lights hy
        rw [lights] at hl
        exact hl
  · -- support
    dsimp
    intro p hp
    simp only [Finset.union_assoc, Finset.mem_union] at hp
    simp only [Finset.mem_union]
    have hxsup :=  (hA x hx).support
    replace hp: (p ∈ x.yes ∨ p ∈ x.no) ∨ p ∈ y.yes ∨ p ∈ y.no := by tauto
    rcases hp with hp | hp | hp
    · replace hp : p ∈ x.yes ∪ x.no := Finset.mem_union.mpr hp
      apply hxsup at hp
      simp only [Finset.union_assoc, Finset.mem_union] at hp
      rcases hp with hp | hp | hp
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr hp)
      · right
        apply guessUnion_sub (hp := hp)
        exact fun N_2 a ↦ List.mem_append_left [N] a
    · apply combos_yes hy at hp
      rcases hp with hp | hp
      · right
        rw [← guessUnion_mem]
        use N
        exact ⟨List.mem_concat_self, hp⟩
      · exact Or.inl (Or.inl hp)
    · apply combos_no hy at hp
      rcases hp with hp | hp
      · right
        rw [← guessUnion_mem]
        use N
        exact ⟨List.mem_concat_self, hp⟩
      · exact Or.inl (Or.inr hp)


lemma foldl_inv {s : State l r} (nights : List (Night l r)) {done : List (Night l r)}
  {A : Finset (State l r)} (hA : ∀ x ∈ A, Inv s done x) :
  ∀ t ∈ nights.foldl (fun acc N => merge acc (combos s N)) A, Inv s (done ++ nights) t := by
  induction nights generalizing A done with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    exact hA
  | cons N ns ih =>
    intro t ht
    specialize @ih (done ++ [N]) (merge A (combos s N))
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




@[simp] lemma generatePartialSolutions_nil (s : State l r) :
  generatePartialSolutions [] s = {s} := by
  unfold generatePartialSolutions
  rw [List.foldl_nil]



theorem generatePartialSolutions_inv {nights : List (Night l r)} {s t : State l r}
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
        support := by simp [guessUnion]
      }
    have hfi := foldl_inv nights hdone
    specialize hfi t ht
    simp only [List.nil_append] at hfi
    exact hfi

theorem generatePartialSolutions_sound {nights : List (Night l r)} {s t : State l r}
  (hs : Disjoint s.yes s.no) :
  t ∈ generatePartialSolutions nights s -> consistent nights t.yes := by
  intro ht N hN
  apply generatePartialSolutions_inv (hs:= hs) at ht
  have hn := ht.nights
  rw [lights]
  exact (hn N hN).2


-- soundness: every completion of a leaf is consistent
theorem generatePartialSolutions_leafs_sound {nights : List (Night l r)} {s t : State l r}
  {M : Matches l r} (hs : Disjoint s.yes s.no) :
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


end Merge

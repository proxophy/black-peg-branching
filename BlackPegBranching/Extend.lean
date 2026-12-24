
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

lemma mem_freeLefts (t : State l r) (i : Fin l) :
    i ∈ freeLefts t ↔ ∀ j, (i, j) ∉ t.yes := by
  unfold freeLefts
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]


def completions (t : State l r) : Finset (Matches l r) :=
  ((completeOnFast (Finset.univ ×ˢ freeRights t) (freeRights t) (freeLefts t)).image
      fun C => t.yes ∪ C).filter
    fun M => IsComplete M ∧ Disjoint t.no M


lemma mem_completions (t : State l r) (M : Matches l r) :
    M ∈ completions t ↔
      (∃ C ∈ completeOnFast (Finset.univ ×ˢ freeRights t) (freeRights t) (freeLefts t),
        t.yes ∪ C = M) ∧
      IsComplete M ∧ Disjoint t.no M := by
  unfold completions
  rw [Finset.mem_filter, Finset.mem_image]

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


structure IsPartialSol (dom : List (Fin l × Finset (Fin r))) (used : Finset (Fin r))
    (M : Matches l r) : Prop where
  allowed : ∀ p ∈ M, ∃ D, (p.1, D) ∈ dom ∧ p.2 ∈ D ∧ p.2 ∉ used
  covers : ∀ a D, (a, D) ∈ dom → ∃ b, (a, b) ∈ M
  inj : matchesInjective M
  func : ∀ a b b', (a, b) ∈ M → (a, b') ∈ M → b = b'

lemma notMem_of_fst_notMem {rest : List (Fin l × Finset (Fin r))} {a : Fin l}
    (ha : a ∉ rest.map Prod.fst) (D : Finset (Fin r)) : (a, D) ∉ rest := by
  intro h
  apply ha
  exact List.mem_map_of_mem (f := Prod.fst) h

lemma remove_inv {rest : List (Fin l × Finset (Fin r))} {used D : Finset (Fin r)}
    {M' : Matches l r} {a : Fin l} {b : Fin r}
    (ha : a ∉ rest.map Prod.fst)
    (hab : (a, b) ∉ M')
    (h : IsPartialSol ((a, D) :: rest) used (insert (a, b) M')) :
    IsPartialSol rest (insert b used) M' := by
  have hsub : ∀ p ∈ M', p ∈ insert (a, b) M' := by
    intro p hp
    exact Finset.mem_insert_of_mem hp
  have hnew : (a, b) ∈ insert (a, b) M' := Finset.mem_insert_self (a, b) M'
  constructor
  · -- allowed
    rintro ⟨x, y⟩ hxy
    dsimp only
    have hxa : x ≠ a := by
      intro hxa
      rw [hxa] at hxy
      have hyb : y = b := h.func a y b (hsub _ hxy) hnew
      rw [hyb] at hxy
      exact hab hxy
    have hyb : y ≠ b := by
      intro hyb
      rw [hyb] at hxy
      have hxa' : x = a := h.inj x a b (hsub _ hxy) hnew
      exact hxa hxa'
    obtain ⟨D', hD', hyD, hyu⟩ := h.allowed (x, y) (hsub _ hxy)
    dsimp only at hD' hyD hyu
    rw [List.mem_cons, Prod.mk.injEq] at hD'
    rcases hD' with ⟨hxa', _⟩ | hD'
    · exact absurd hxa' hxa
    · refine ⟨D', hD', hyD, ?_⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨hyb, hyu⟩
  · -- covers
    intro a2 D2 hD2
    have hne : a2 ≠ a := by
      intro heq
      rw [heq] at hD2
      exact notMem_of_fst_notMem ha D2 hD2
    obtain ⟨b2, hb2⟩ := h.covers a2 D2 (List.mem_cons_of_mem _ hD2)
    rw [Finset.mem_insert, Prod.mk.injEq] at hb2
    rcases hb2 with ⟨heq, _⟩ | hb2
    · exact absurd heq hne
    · exact ⟨b2, hb2⟩
  · -- inj
    intro i j k hik hjk
    exact h.inj i j k (hsub _ hik) (hsub _ hjk)
  · -- func
    intro x y z hxy hxz
    exact h.func x y z (hsub _ hxy) (hsub _ hxz)

lemma insert_inv {rest : List (Fin l × Finset (Fin r))} {used D : Finset (Fin r)}
    {M' : Matches l r} {a : Fin l} {b : Fin r}
    (ha : a ∉ rest.map Prod.fst)
    (hbm : b ∈ D \ used)
    (h : IsPartialSol rest (insert b used) M') :
    IsPartialSol ((a, D) :: rest) used (insert (a, b) M') := by
  obtain ⟨hbD, hbu⟩ := Finset.mem_sdiff.mp hbm
  -- the new pair (a, b) shares no component with any pair in M'
  have hfresh : ∀ x y, (x, y) ∈ M' → x ≠ a ∧ y ≠ b := by
    intro x y hxy
    obtain ⟨D', hD', _, hyu⟩ := h.allowed (x, y) hxy
    dsimp only at hD' hyu
    rw [Finset.mem_insert, not_or] at hyu
    constructor
    · intro hxa
      rw [hxa] at hD'
      exact notMem_of_fst_notMem ha D' hD'
    · exact hyu.1
  constructor
  · -- allowed
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with hp | hp
    · rw [hp]
      exact ⟨D, List.mem_cons_self, hbD, hbu⟩
    · obtain ⟨D', hD', hpD, hpu⟩ := h.allowed p hp
      rw [Finset.mem_insert, not_or] at hpu
      exact ⟨D', List.mem_cons_of_mem _ hD', hpD, hpu.2⟩
  · -- covers
    intro a1 D1 h1
    rw [List.mem_cons, Prod.mk.injEq] at h1
    rcases h1 with ⟨ha1, _⟩ | h1
    · rw [ha1]
      exact ⟨b, Finset.mem_insert_self _ _⟩
    · obtain ⟨b1, hb1⟩ := h.covers a1 D1 h1
      exact ⟨b1, Finset.mem_insert_of_mem hb1⟩
  · -- inj
    intro i j k hik hjk
    rw [Finset.mem_insert, Prod.mk.injEq] at hik hjk
    rcases hik with ⟨hi, hk⟩ | hik
    · rcases hjk with ⟨hj, _⟩ | hjk
      · rw [hi, hj]
      · exact absurd hk (hfresh j k hjk).2
    · rcases hjk with ⟨_, hk⟩ | hjk
      · exact absurd hk (hfresh i k hik).2
      · exact h.inj i j k hik hjk
  · -- func
    intro x y z hxy hxz
    rw [Finset.mem_insert, Prod.mk.injEq] at hxy hxz
    rcases hxy with ⟨hx, hy⟩ | hxy
    · rcases hxz with ⟨_, hz⟩ | hxz
      · rw [hy, hz]
      · exact absurd hx (hfresh x z hxz).1
    · rcases hxz with ⟨hx, _⟩ | hxz
      · exact absurd hx (hfresh x y hxy).1
      · exact h.func x y z hxy hxz

theorem mem_partialSols {dom : List (Fin l × Finset (Fin r))} {used : Finset (Fin r)}
    {M : Matches l r} (hnd : (dom.map Prod.fst).Nodup) :
    M ∈ partialSols dom used ↔ IsPartialSol dom used M := by
  induction dom generalizing used M with
  | nil =>
    simp only [partialSols, Finset.mem_singleton]
    constructor
    · intro hM
      rw [hM]
      constructor
      · intro p hp
        exact absurd hp (Finset.notMem_empty p)
      · intro a D hD
        simp at hD
      · intro i j k hik
        exact absurd hik (Finset.notMem_empty _)
      · intro x y z hxy
        exact absurd hxy (Finset.notMem_empty _)
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨D, hD, _⟩ := h.allowed p hp
      simp at hD
  | cons head rest ih =>
    obtain ⟨a, D⟩ := head
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha, hrnd⟩ := hnd
    simp only [partialSols, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨b, hbm, M', hM', rfl⟩
      rw [ih hrnd] at hM'
      exact insert_inv ha hbm hM'
    · intro h
      obtain ⟨b, hb⟩ := h.covers a D List.mem_cons_self
      obtain ⟨D1, hD1, hbD1, hbu⟩ := h.allowed (a, b) hb
      dsimp only at hD1 hbD1 hbu
      rw [List.mem_cons, Prod.mk.injEq] at hD1
      rcases hD1 with ⟨_, hD1⟩ | hD1
      · rw [hD1] at hbD1
        have hbm : b ∈ D \ used := Finset.mem_sdiff.mpr ⟨hbD1, hbu⟩
        have hM : insert (a, b) (M \ {(a, b)}) = M :=
          Finset.insert_sdiff_self_of_mem hb
        refine ⟨b, hbm, M \ {(a, b)}, ?_, hM⟩
        rw [ih hrnd]
        have hab : (a, b) ∉ M \ {(a, b)} := by
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          intro hmem
          exact hmem.2 rfl
        rw [← hM] at h
        exact remove_inv ha hab h
      · exact absurd hD1 (notMem_of_fst_notMem ha D1)


def allowedRights (t : State l r) (a : Fin l) : Finset (Fin r) :=
  (freeRights t).filter fun j => (a, j) ∉ t.no



def stage1 (t : State l r) : Finset (Matches l r) :=
  partialSols (((freeLefts t).sort (· ≤ ·)).map fun a => (a, allowedRights t a)) ∅

lemma mem_stage1 (t : State l r) (P : Matches l r) :
    P ∈ stage1 t ↔
      (∀ p ∈ P, p.1 ∈ freeLefts t ∧ p.2 ∈ allowedRights t p.1) ∧
      (∀ a ∈ freeLefts t, ∃ b, (a, b) ∈ P) ∧
      matchesInjective P ∧
      (∀ a b b', (a, b) ∈ P → (a, b') ∈ P → b = b') := by
  sorry

lemma freeLefts_after_stage1 (t : State l r) (P : Matches l r)
    (hP : ∀ a ∈ freeLefts t, ∃ b, (a, b) ∈ P) :
    freeLefts ⟨t.yes ∪ P, t.no⟩ = ∅ := by
  sorry

lemma stage1_sound (t : State l r) (P M : Matches l r)
    (hP : P ∈ stage1 t)
    (hM : M ∈ completions ⟨t.yes ∪ P, t.no⟩) :
    M ∈ t.ext := by
  sorry

lemma stage1_complete (t : State l r) (M : Matches l r)
    (hM : M ∈ t.ext) :
    ∃ P ∈ stage1 t, M ∈ completions ⟨t.yes ∪ P, t.no⟩ := by
  sorry


def extendTwoStage (t : State l r) : Finset (Matches l r) :=
  (stage1 t).biUnion (fun P => completions ⟨t.yes ∪ P, t.no⟩)

lemma exists_choice (t : State l r) (M : Matches l r)
  (h : ∀ a, ∃ b, (a, b) ∈ M) :
  ∃ P ⊆ M,
    (∀ p ∈ P, p.1 ∈ freeLefts t) ∧
    (∀ a ∈ freeLefts t, ∃ b, (a, b) ∈ P) ∧
    (∀ a b b', (a, b) ∈ P → (a, b') ∈ P → b = b') := by sorry


theorem extendTwoStage_eq_ext (t : State l r) : extendTwoStage t = t.ext := by
  sorry


end Extend

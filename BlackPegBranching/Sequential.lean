import Mathlib.Data.Finset.Powerset      -- powersetCard
import Mathlib.Data.Fintype.Perm         -- Fintype (Equiv.Perm _)
import Mathlib.Data.Fintype.Prod

import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop

set_option linter.style.header false

namespace Sequential

abbrev Pair (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

structure State (n : ℕ) where
  yes : Finset (Pair n)
  no : Finset (Pair n)


structure Night (n : ℕ) where
  guess : Equiv.Perm (Fin n)
  lights : ℕ

def lights (σ g : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i = g i).card

def pairs (g : Equiv.Perm (Fin n)) : Finset (Pair n) :=
  Finset.univ.image fun i => (i, g i)

def Consistent (nights : List (Night n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ N ∈ nights, lights σ N.guess = N.lights

instance (nights : List (Night n)) : DecidablePred (Consistent nights) :=
  fun σ => by unfold Consistent; infer_instance

def State.ext (s : State n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ =>
    (∀ p ∈ s.yes, σ p.1 = p.2) ∧ ∀ p ∈ s.no, σ p.1 ≠ p.2

def free (s : State n) (g : Equiv.Perm (Fin n)) : Finset (Pair n) :=
  pairs g \ (s.yes ∪ s.no)

def isect (s : State n) (g : Equiv.Perm (Fin n)) : ℕ  :=
  (pairs g ∩ s.yes).card

def branch (s : State n) (fr C : Finset (Pair n)) : State n :=
  ⟨s.yes ∪ C, s.no ∪ (fr \ C)⟩


/-- Under σ ∈ s.ext, a night's lights are the confirmed pairs plus the
    free pairs that σ gets right. -/
lemma lights_eq (s : State n) (g σ : Equiv.Perm (Fin n)) (hσ : σ ∈ s.ext) :
    lights σ g = isect s g +
      ((free s g).filter (fun p => σ p.1 = p.2)).card := by
  simp only [isect]
  have hl: lights σ g = ((pairs g).filter (fun p => σ p.1 = p.2) ).card := by
    simp only [lights, pairs]
    have h: {p ∈ Finset.image (fun i ↦ (i, g i)) Finset.univ | σ p.1 = p.2} =
      (Finset.univ.filter (fun i ↦ σ i = g i)).image (fun i ↦ (i, g i)) := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hpairs, hp⟩
        rcases Finset.mem_image.mp hpairs with ⟨i, _hi, rfl⟩
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩, rfl⟩
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨_hi, hgi⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hgi⟩
    rw [h]
    symm
    apply Finset.card_image_of_injective
    exact Function.LeftInverse.injective (g := Prod.fst) (fun i => rfl)
  have hA: (pairs g).filter (fun p => σ p.1 = p.2)
    = (pairs g ∩ s.yes) ∪ (free s g).filter (fun p => σ p.1 = p.2) := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union]
      by_cases h: p ∈ s.yes
      · left
        rw [Finset.mem_inter]
        exact ⟨hp.1, h⟩
      · right
        rw [Finset.mem_filter, free, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · constructor
          · exact hp.1
          · rw [not_or]
            constructor
            · exact h
            · by_contra hc
              obtain ⟨hy, hn⟩ := (Finset.mem_filter.mp hσ).2
              apply hn at hc
              obtain ⟨_, hp ⟩ := hp
              contradiction
        · exact hp.2
    · intro hp
      rw [Finset.mem_filter]
      rw [Finset.mem_union] at hp
      obtain ⟨hy, hn⟩ := (Finset.mem_filter.mp hσ).2
      rcases hp with (h1 | h2)
      · rw [Finset.mem_inter]  at h1
        exact ⟨h1.1, hy p h1.2 ⟩
      · rw [Finset.mem_filter, free, Finset.mem_sdiff] at h2
        exact ⟨h2.1.1, h2.2 ⟩
  have hi : (pairs g ∩ s.yes) ∩ (free s g).filter (fun p => σ p.1 = p.2) = ∅ := by
    simp only [free]
    ext p
    constructor
    · intro hp
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at hp
      obtain ⟨⟨_, hy⟩, ⟨_, hnot⟩, _⟩ := hp
      exact absurd (Or.inl hy) hnot
    · intro hp
      simp at hp
  rw [hl, hA]
  refine Finset.card_union_of_disjoint ?_
  exact Finset.disjoint_iff_inter_eq_empty.mpr hi

/-- Extensions of a branch are the extensions of s whose correct free pairs
    are exactly C. -/
lemma branch_ext (s : State n) (fr C : Finset (Pair n)) (hC : C ⊆ fr) :
    (branch s fr C).ext =
      s.ext.filter (fun σ => fr.filter (fun p => σ p.1 = p.2) = C) := by
  ext σ
  simp only [State.ext, branch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
   Finset.mem_sdiff]
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨⟨fun p hp => hy p (Or.inl hp), fun p hp => hn p (Or.inl hp)⟩, ?_⟩
    ext p
    constructor
    · intro h
      simp only [Finset.mem_filter] at h
      obtain ⟨h1, h2⟩ := h
      by_contra hpC
      exact hn p (Or.inr ⟨h1, hpC⟩ ) h2
    · intro hpC
      simp only [Finset.mem_filter]
      constructor
      · exact hC hpC
      · apply  hy
        right
        exact hpC
  · rintro ⟨⟨hy, hn⟩, hf⟩
    refine ⟨?_, ? _⟩
    · rintro p (hp | hp)
      · exact hy p hp
      · have : p ∈ fr.filter (fun p => σ p.1 = p.2) := by rw [hf]; exact hp
        exact (Finset.mem_filter.mp this).2
    · rintro p (hp | ⟨hpf, hpC⟩)
      · exact hn p hp
      · intro h
        apply hpC
        rw [← hf]
        exact Finset.mem_filter.mpr ⟨hpf, h⟩


-- one night
noncomputable def step (s : State n) (N : Night n) : List (State n) :=
  if isect s N.guess ≤ N.lights then
    ((free s N.guess).powersetCard (N.lights - isect s N.guess)).toList.map
      (branch s (free s N.guess))
  else []



theorem step_disjoint (s : State n) (g : Equiv.Perm (Fin n)) (m : ℕ) :
    Set.PairwiseDisjoint ↑((free s g).powersetCard m)
      (fun C => (branch s (free s g) C).ext) := by
    intro C1 hC1 C2 hC2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hσ1 hσ2
    have h1 : C1 ⊆ free s g := by
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hC1
      exact hC1.1
    have h2 : C2 ⊆ free s g := by
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hC2
      exact hC2.1
    rw [branch_ext (hC := h1), Finset.mem_filter] at hσ1
    rw [branch_ext (hC := h2), Finset.mem_filter] at hσ2
    have : C1 = C2 := by
      rw [← hσ1.2, ← hσ2.2]
    contradiction


theorem step_correct (s : State n) (g : Equiv.Perm (Fin n)) (k : ℕ) :
  s.ext.filter (fun σ => lights σ g = k) =
  if isect s g ≤ k then
    ((free s g).powersetCard (k - isect s g)).biUnion
      (fun C => (branch s (free s g) C).ext)
  else ∅
   := by
      split_ifs with h
      · ext σ
        constructor
        · intro hσ
          rw [Finset.mem_filter] at hσ
          refine Finset.mem_biUnion.mpr ?_
          use (free s g).filter (fun p => σ p.1 = p.2)
          constructor
          · rw [Finset.mem_powersetCard]
            constructor
            · exact Finset.filter_subset (fun p ↦ σ p.1 = p.2) (free s g)
            · obtain ⟨hσ1, hl⟩ := hσ
              rw [lights_eq s g σ hσ1] at hl
              omega
          · rw [branch_ext]
            · rw [Finset.mem_filter]
              exact ⟨hσ.1, rfl⟩
            · exact Finset.filter_subset (fun p ↦ σ p.1 = p.2) (free s g)
        · intro hσ
          rw [Finset.mem_filter]
          rw [Finset.mem_biUnion ] at hσ
          obtain ⟨a, ⟨ha, hσ⟩ ⟩ := hσ
          rw [Finset.mem_powersetCard] at ha
          rw [branch_ext s (free s g) a ha.1] at hσ
          rw [Finset.mem_filter] at hσ
          constructor
          · exact hσ.1
          · rw [lights_eq s g σ hσ.1]
            rw [hσ.2]
            omega
      · apply Finset.eq_empty_of_forall_notMem
        intro σ hσ
        obtain ⟨hσ1, hl⟩ := Finset.mem_filter.mp hσ
        rw [lights_eq s g σ hσ1] at hl
        omega


lemma step_mem (s : State n) (N : Night n) (σ : Equiv.Perm (Fin n)) :
    (σ ∈ s.ext ∧ lights σ N.guess = N.lights) ↔ ∃ t ∈ step s N, σ ∈ t.ext := by
    have hstc := Finset.ext_iff.mp (step_correct s N.guess N.lights) σ
    constructor
    · intro hσ
      unfold step
      split_ifs with h
      · simp only [h, Finset.mem_filter, ↓reduceIte, Finset.mem_biUnion] at hstc
        rw [hstc] at hσ
        obtain ⟨a, ha, hσa⟩ := hσ
        use branch s (free s N.guess) a
        constructor
        · rw [List.mem_map]
          use a
          constructor
          · exact Finset.mem_toList.mpr ha
          · rfl
        · exact hσa
      · by_contra hc
        obtain hl := hσ.2
        rw [lights_eq s N.guess σ hσ.1] at hl
        omega
    · intro hσ
      rw [Finset.mem_filter] at hstc
      rw [hstc]
      obtain ⟨t, ht⟩  := hσ
      split_ifs with h
      · simp only [step, List.mem_ite_nil_right, List.mem_map, Finset.mem_toList,
        Finset.mem_powersetCard] at ht
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
        obtain ⟨⟨hl, ⟨a, ha⟩⟩, hσ⟩ :=  ht
        use a
        constructor
        · exact ha.1
        · rw [ha.2]
          exact hσ
      · have h0 : step s N = [] := by
          unfold step
          rw [ite_eq_right h]
        rw [h0] at ht
        exact absurd ht.1 List.not_mem_nil

-- all nights
noncomputable def solve : List (Night n) → State n → List (State n)
  | [], s => [s]
  | N :: ns, s => (step s N).flatMap (solve ns)


theorem solve_correct (nights : List (Night n)) (s : State n)
    (σ : Equiv.Perm (Fin n)) :
    (σ ∈ s.ext ∧ Consistent nights σ) ↔ ∃ t ∈ solve nights s, σ ∈ t.ext := by
  induction nights generalizing s with
  | nil => simp [solve, Consistent]
  | cons N ns ih =>
    simp only [solve]
    constructor
    · intro ⟨hs, hc⟩
      have hcn : lights σ N.guess = N.lights :=hc N List.mem_cons_self
      have hcns : Consistent ns σ := fun M hM => hc M (List.mem_cons_of_mem N hM)
      -- leaf of s after step s N
      have ht1 :  ∃ t ∈ step s N, σ ∈ t.ext := by
        rw [← (step_mem s N σ)]
        exact ⟨hs, hcn⟩
      obtain ⟨t1, ht1 ⟩ := ht1
      -- leaf of t1 after solve ns
      have hu : ∃ u ∈ solve ns t1, σ ∈ u.ext := by
        rw [← ih]
        exact ⟨ht1.2, hcns ⟩
      obtain ⟨u, hu, hσu⟩ := hu
      use u
      rw [List.mem_flatMap]
      constructor
      · use t1
        exact ⟨ht1.1, hu⟩
      · exact hσu
    · intro hσ
      obtain ⟨u, hu⟩ := hσ
      rw [List.mem_flatMap] at hu
      obtain ⟨t1, ht1⟩ := hu.1
      have hsolve: ∃t ∈ solve ns t1, σ ∈ t.ext := by
        use u
        constructor
        · exact ht1.2
        · exact hu.2
      rw [← (ih t1)] at hsolve
      have hstep: σ ∈ s.ext ∧ lights σ N.guess = N.lights := by
        rw [step_mem]
        use t1
        exact ⟨ht1.1, hsolve.1⟩
      constructor
      · exact hstep.1
      · rw [Consistent]
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · exact hstep.2
        · rw [Consistent] at hsolve
          exact hsolve.2



lemma ext_empty_state : (⟨∅, ∅⟩ : State n).ext = Finset.univ := by
  simp [State.ext]

lemma branch_ext_subset (s : State n) (fr C : Finset (Pair n)) : (branch s fr C).ext ⊆ s.ext := by
  simp only [branch, State.ext]
  intro x hx
  simp only [Prod.forall, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  constructor
  · intro a b hab
    apply hx.1
    exact Finset.mem_union_left C hab
  · intro a b hab
    apply hx.2
    exact Finset.mem_union_left (fr \ C) hab

#check step_disjoint
#check solve_correct


theorem card_solutions (nights : List (Night n)) (s : State n) :
    (s.ext.filter (Consistent nights)).card =
      ((solve nights s).map (fun t => t.ext.card)).sum := by
  induction nights generalizing s with
  | nil =>
    have hsolve: solve [] s = [s] := by simp [solve]
    rw [solve, List.map_singleton, List.sum_singleton]
    rw [Finset.card_filter_eq_iff ]
    intro x hx
    simp only [Consistent]
    intro N hN
    simp at hN
  | cons N ns ih =>
    -- have: (List.map (fun t ↦ t.ext.card) (solve (N :: ns) s)).sum =  ((solve (N :: ns) s).flatten).card := by sorry

    sorry

end Sequential

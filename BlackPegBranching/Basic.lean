
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

set_option linter.style.header false
-- set_option trace.Meta.synthInstance true

variable {l r : ℕ}

namespace Basic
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


lemma completeMatchesCover (M : Matches l r)
  (hM : M ∈ allCompleteMatches) :
  ∀ i : Fin l, ∃ j : Fin r, (i, j) ∈ M := by
  intro i
  simp only [allCompleteMatches, Finset.mem_filter, IsComplete, matchesInjective] at hM
  obtain ⟨hm1, ⟨hm2, ⟨hm3, hm4⟩⟩⟩ := hM
  exact hm4 i


lemma completeMatchesInjective (M : Matches l r)
  (hM : M ∈ allCompleteMatches) :
  ∀ i j: Fin l, ∀ k : Fin r, (i, k) ∈ M → (j, k) ∈ M → i = j := by
  intro i j
  simp only [allCompleteMatches, IsComplete, Finset.mem_filter, matchesInjective] at hM
  obtain ⟨hm1, ⟨hm2, ⟨hm3, hm4⟩⟩⟩ := hM
  exact hm2 i j


instance (M : Matches l r) : Decidable (matchesInjective M) := by
  unfold matchesInjective
  infer_instance

def consistent (nights : List (Night l r)) (g : Matches l r) : Prop :=
  ∀ N ∈ nights, lights g N.guess = N.lights

instance (nights : List (Night l r)) : DecidablePred (consistent nights) :=
  fun σ => by unfold consistent; infer_instance

structure State (l r : ℕ) where
  yes : Finset (Pair l r)
  no : Finset (Pair l r)
  deriving DecidableEq

def State.ext (s : State l r) : Finset (Matches l r) :=
  allCompleteMatches.filter fun M =>
    (∀ p ∈ s.yes, p ∈ M ) ∧ ∀ p ∈ s.no,  p ∉ M

def free (s : State l r) (g : Matches l r) : Finset (Pair l r) :=
  g \ (s.yes ∪ s.no)

def isect (s : State l r) (g : Matches l r) : ℕ  :=
  (g ∩ s.yes).card

def branch (s : State l r) (fr C : Finset (Pair l r)) : State l r :=
  ⟨s.yes ∪ C, s.no ∪ (fr \ C)⟩


end Basic

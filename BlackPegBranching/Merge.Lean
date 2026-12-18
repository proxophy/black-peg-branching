import Mathlib.Data.Finset.Powerset
import BlackPegBranching.Basic
open Basic

set_option linter.style.header false

variable {l r : ℕ}
variable (h : l ≤ r)

namespace Merge

noncomputable def combos (s : State l r) (N : Night l r) : Finset (State l r) :=
  if isect s N.guess ≤ N.lights then
    ((free s N.guess).powersetCard (N.lights - isect s N.guess)).image
      (fun m => ⟨s.yes ∪ m, s.no ∪ (free s N.guess \ m)⟩)
  else ∅

def merge (l1 l2 : Finset (State l r)) : Finset (State l r) :=
  ((l1 ×ˢ l2).image fun (x, y) => (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r))
    |>.filter (fun x => matchesInjective x.yes ∧ ∀ p ∈ x.yes, p ∉ x.no)

noncomputable def generatePartialSolutions (nights : List (Night l r)) (s : State l r) :
    Finset (State l r) :=
  nights.foldl (fun acc N => merge acc (combos s N)) {s}


theorem generatePartialSolutions_sound (nights : List (Night l r)) (s t : State l r) :
  t ∈ generatePartialSolutions nights s -> consistent nights t.yes := by sorry

-- soundness: every completion of a leaf is consistent
theorem generatePartialSolutions_leafs_sound (nights : List (Night l r)) (s t : State l r)
  (M : Matches l r) :
    t ∈ generatePartialSolutions nights s → M ∈ t.ext → consistent nights M := by
    sorry

-- completeness: every consistent completion of s lies in some leaf
theorem generatePartialSolutions_complete (nights : List (Night l r)) (s t : State l r) :
    M ∈ s.ext → consistent nights M → ∃ t ∈ generatePartialSolutions nights s, M ∈ t.ext := by sorry


end Merge

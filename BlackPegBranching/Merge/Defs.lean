import BlackPegBranching.Basic
import BlackPegBranching.Combos

/-! Definitions of the functions needed for the merging algorithm  -/

variable {l r : ℕ}

open Basic
open Combos

namespace Merge

def merge (l1 l2 : Finset (State l r)) : Finset (State l r) :=
  ((l1 ×ˢ l2).image fun (x, y) => (⟨x.yes ∪ y.yes, x.no ∪ y.no⟩ : State l r))
    |>.filter (fun x => matchesInjective x.yes ∧ ∀ p ∈ x.yes, p ∉ x.no)

def guessUnion : List (Night l r) → Finset (Pair l r)
  | [] => ∅
  | N :: ns => N.guess ∪ guessUnion ns

def generatePartialSolutions (nights : List (Night l r)) (s : State l r) :
    Finset (State l r) :=
  nights.foldl (fun acc N => merge acc (combos s N)) {s}

end Merge

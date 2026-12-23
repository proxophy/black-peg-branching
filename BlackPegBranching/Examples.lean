
import Mathlib.Data.Finset.Sort

import BlackPegBranching.Basic
import BlackPegBranching.Extend

open Basic
open Extend

#eval completeOnFast (l := 2) (r := 3)
  (Finset.univ ×ˢ ({1, 2} : Finset (Fin 3)))
  ({1, 2} : Finset (Fin 3))
  ({1} : Finset (Fin 2))

#eval completeOnFast (l := 2) (r := 3)
  (Finset.univ ×ˢ ({0,1,2} : Finset (Fin 3)))
  ({1} : Finset (Fin 3))
  ({}: Finset (Fin 2))

def exT : State 2 3 := ⟨{(0, 0)}, ∅⟩
#eval completions exT
#eval (completions exT).card      -- expected: 3
#eval (exT.ext).card              -- same number, once `completions_eq_ext` is proved

#eval (partialSols (l := 3) (r := 3) [(0, {0, 1}), (1, {1, 2}), (2, {0, 2})] ∅)

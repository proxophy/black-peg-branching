
import Mathlib.Data.Finset.Sort

import BlackPegBranching.Basic
import BlackPegBranching.Extend

open Basic
open Extend

#eval completeOnFast (l := 2) (r := 3)
  (Finset.univ ×ˢ ({1, 2} : Finset (Fin 3)))
  ({1, 2} : Finset (Fin 3))
  ({1} : Finset (Fin 2))

def exT : State 2 3 := ⟨{(0, 0)}, ∅⟩
#eval completions exT
#eval (completions exT).card      -- expected: 3
#eval (exT.ext).card              -- same number, once `completions_eq_ext` is proved

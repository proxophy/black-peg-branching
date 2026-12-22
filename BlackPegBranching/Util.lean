

import Mathlib.Data.Finset.Lattice.Basic

/-! Miscellaneous lemmas -/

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

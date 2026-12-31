module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_squares.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}

variable {b : V ⟶ S} {j : S ⟶ K}
  {d a : V ⟶ V} {e c : K ⟶ K} {x y : S ⟶ S}

omit [Preadditive C] in
/-- One may compose maps commuting with the two boundary arrows. -/
theorem bigJFixed_boundary_squares.comp (h : bigJFixed_boundary_squares b j d e x)
    (k : bigJFixed_boundary_squares b j a c y) :
    bigJFixed_boundary_squares b j (d ≫ a) (e ≫ c) (x ≫ y) := by
  obtain ⟨hl,hr⟩ := (bigJFixed_boundary_squares_iff ..).mp h
  obtain ⟨kl,kr⟩ := (bigJFixed_boundary_squares_iff ..).mp k
  exact (bigJFixed_boundary_squares_iff ..).mpr
    ⟨by rw [← Category.assoc, hl, Category.assoc, kl, Category.assoc],
      by rw [Category.assoc, kr, ← Category.assoc, hr, Category.assoc]⟩

/-- One may add maps commuting with the two boundary arrows. -/
theorem bigJFixed_boundary_squares.add (h : bigJFixed_boundary_squares b j d e x)
    (k : bigJFixed_boundary_squares b j a c y) :
    bigJFixed_boundary_squares b j (d + a) (e + c) (x + y) := by
  obtain ⟨hl,hr⟩ := (bigJFixed_boundary_squares_iff ..).mp h
  obtain ⟨kl,kr⟩ := (bigJFixed_boundary_squares_iff ..).mp k
  exact (bigJFixed_boundary_squares_iff ..).mpr
    ⟨by rw [Preadditive.comp_add, hl, kl, Preadditive.add_comp],
      by rw [Preadditive.add_comp, hr, kr, Preadditive.comp_add]⟩

/-- One may subtract maps commuting with the two boundary arrows. -/
theorem bigJFixed_boundary_squares.sub (h : bigJFixed_boundary_squares b j d e x)
    (k : bigJFixed_boundary_squares b j a c y) :
    bigJFixed_boundary_squares b j (d - a) (e - c) (x - y) := by
  obtain ⟨hl,hr⟩ := (bigJFixed_boundary_squares_iff ..).mp h
  obtain ⟨kl,kr⟩ := (bigJFixed_boundary_squares_iff ..).mp k
  exact (bigJFixed_boundary_squares_iff ..).mpr
    ⟨by rw [Preadditive.comp_sub, hl, kl, Preadditive.sub_comp],
      by rw [Preadditive.sub_comp, hr, kr, Preadditive.comp_sub]⟩

omit [Preadditive C] in
/-- Inverses of the three isomorphisms again commute with the two arrows. -/
theorem bigJFixed_boundary_squares.inverse (h : bigJFixed_boundary_squares b j d e x)
    [IsIso d] [IsIso e] [IsIso x] :
    bigJFixed_boundary_squares b j (inv d) (inv e) (inv x) := by
  obtain ⟨hl,hr⟩ := (bigJFixed_boundary_squares_iff ..).mp h
  refine (bigJFixed_boundary_squares_iff ..).mpr ⟨?_,?_⟩
  · rw [IsIso.eq_inv_comp, ← Category.assoc, ← hl, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · rw [IsIso.inv_comp_eq, ← Category.assoc, hr, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]

/-- Zero actions on the outer objects mean that both boundary tests vanish. -/
theorem bigJFixed_boundary_squares_zero :
    bigJFixed_boundary_squares b j 0 0 x ↔ b ≫ x = 0 ∧ x ≫ j = 0 := by
  simp only [bigJFixed_boundary_squares_iff, comp_zero, zero_comp]

end HodgeAtoms.Stack

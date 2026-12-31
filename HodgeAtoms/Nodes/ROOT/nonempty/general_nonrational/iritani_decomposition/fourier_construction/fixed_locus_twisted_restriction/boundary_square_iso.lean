module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_operations

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {V S K : C}

variable {b : V ⟶ S} {j : S ⟶ K}
  {d a : V ⟶ V} {e c : K ⟶ K} {x y : S ⟶ S}

omit [Preadditive C] in
/-- If every lift of a pair of isomorphisms through two arrows is invertible
and one such lift exists, the same criterion holds for their squares. -/
theorem bigJFixed_boundary_square_iso [IsIso d] [IsIso e]
    (h : bigJFixed_boundary_squares b j d e x)
    (test : ∀ t, bigJFixed_boundary_squares b j d e t → IsIso t)
    (y : S ⟶ S) (hy : bigJFixed_boundary_squares b j (d ≫ d) (e ≫ e) y) : IsIso y := by
  have hx := test x h
  have hw : IsIso (inv x ≫ y) := test _
    (by simpa only [IsIso.inv_hom_id_assoc] using h.inverse.comp hy)
  rw [← IsIso.hom_inv_id_assoc x y]
  infer_instance

end HodgeAtoms.Stack

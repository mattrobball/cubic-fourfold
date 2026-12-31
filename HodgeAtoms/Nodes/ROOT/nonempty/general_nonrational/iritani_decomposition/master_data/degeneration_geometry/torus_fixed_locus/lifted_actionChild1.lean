module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.smooth_center_codimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Codimension is additive along a smooth connected closed subvariety. Let `X` be a smooth
connected projective complex variety and `Z ⊆ X` a smooth connected closed subvariety of
codimension `r`, i.e. every generic point `z` of `Z` (a point of coheight `0` in `Z`) has
codimension `Order.coheight (ι z) = r` in `X`. Then for every point `z` of `Z` its codimension
in `Z` is a finite number `m` and its codimension in `X` is `m + r`. Codimension of a scheme
point is `Order.coheight` for the specialization order, as in Mathlib's algebraic cycles. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action.child1"]
theorem coheight_subscheme_add_codimension
    (X : Over (Spec (CommRingCat.of ℂ)))
    (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ)
    (_hcodim : ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z) :=
  coheight_subscheme_add_codimension_of_smooth X Z r _hcodim

end HodgeAtoms

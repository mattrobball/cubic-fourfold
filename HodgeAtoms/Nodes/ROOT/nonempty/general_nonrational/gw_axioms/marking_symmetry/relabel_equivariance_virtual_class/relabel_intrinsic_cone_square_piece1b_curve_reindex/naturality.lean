module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The naturality isomorphism of the marking reindexing on the universal curve: the
underlying family reindexing commutes with base change, and the extra section is preserved. -/
noncomputable def curvePseudofunctorReindexNatIso (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) :
    (MarkedCurveSections.curvePseudofunctor.{u} n).map f ≫
        (MarkedCurveSections.reindexCurveFunctor σ b.as.unop).toCatHom ≅
      (MarkedCurveSections.reindexCurveFunctor σ a.as.unop).toCatHom ≫
        (MarkedCurveSections.curvePseudofunctor.{u} n).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun X => eqToIso (curveRestrictReindexObjEq_aux n σ f.as X))
    (fun {_X _Y} φ => curveRestrictReindexNatIso_naturality_aux n σ f φ))

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import all HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The 2-cell of `twoCartesianSquareAt_of_fiberwiseEquiv_comp π₁ π₂ θ hθ eπ` is
`eπ ≪≫ (Bicategory.rightUnitor π₁).symm`. -/
theorem cartesianSquareCell_twoCartesianSquareAt_of_fiberwiseEquiv_comp
    {U₁ U₂ M : StackInGroupoids.{u}}
    (π₁ : StackInGroupoids.Hom U₁ M) (π₂ : StackInGroupoids.Hom U₂ M)
    (θ : StackInGroupoids.Hom U₁ U₂)
    (hθ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence)
    (eπ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := M.toSchPseudofunctor)) (θ.vcomp π₂) π₁) :
    cartesianSquareCell (twoCartesianSquareAt_of_fiberwiseEquiv_comp π₁ π₂ θ hθ eπ) =
      eπ ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) π₁).symm := by
  rw [cartesianSquareCell_eq_comm]
  dsimp only [twoCartesianSquareAt_of_fiberwiseEquiv_comp]
  rw [TwoCartesianSquareAt.comm_mk_self]

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.scheme_pairing
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat.api
import TauCeti.AlgebraicGeometry.Modules.Dual
public section
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_rightEvaluation {T : Scheme.{0}} (E : FiniteLocallyFreeSheaf T)
    (s : Γ(E.obj, ⊤)) (θ : Γ(E.dual.obj, ⊤)) :
    (verticalEvaluation E s).app ⊤ θ = (𝟙_ T.Modules).unitHomEquivTop
      ((λ_ (𝟙_ T.Modules)).inv ≫
        (E.obj.unitHomEquivTop.symm s ⊗ₘ E.dual.obj.unitHomEquivTop.symm θ) ≫ flfEval E) := by
  rw [verticalEvaluation_apply, flfEval_sections_eq_comp_left, Scheme.Modules.unitHomEquivTop_comp,
    Equiv.apply_symm_apply, flfEval_eq, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl
end HodgeAtoms.Stack

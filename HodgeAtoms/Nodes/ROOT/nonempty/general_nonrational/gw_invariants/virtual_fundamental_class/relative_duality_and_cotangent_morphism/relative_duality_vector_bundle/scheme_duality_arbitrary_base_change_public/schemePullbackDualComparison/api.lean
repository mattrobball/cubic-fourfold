module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- Unfolding equation for `schemePullbackDualComparison`. -/
theorem schemePullbackDualComparison_def
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules) [V.IsQuasicoherent] :
    schemePullbackDualComparison g' V =
      ((AlgebraicGeometry.Scheme.Modules.pullback g').ihomComparison V).app (𝟙_ C.Modules) ≫
        (ihom ((Scheme.Modules.pullback g').obj V)).map
          (Scheme.Modules.pullbackObjUnitIso g').hom := by
  rfl

/-- Unfolding equation for `schemeCoefficientPullback`. -/
theorem schemeCoefficientPullback_def
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules) [V.IsQuasicoherent]
    (ω : C.Modules) (ω' : C'.Modules) (bω : (Scheme.Modules.pullback g').obj ω ⟶ ω') :
    schemeCoefficientPullback g' V ω ω' bω =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') (SheafOfModules.dual V) ω ≫
        (schemePullbackDualComparison g' V ⊗ₘ bω) := by
  rfl

end HodgeAtoms

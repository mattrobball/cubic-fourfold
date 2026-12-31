module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
universe u

/-- For a Deligne–Mumford stack `X` and an étale chart `U = (V, v)` of `X`, the slice
`X_et / U` of the small étale site of `X` over `U` is equivalent to the small étale site
`(h_V)_et` of the stack of the algebraic space `V`. Its functor is the forgetful functor
`sliceForgetFunctor` (keep the space of a slice object and give it the map to `V` underlying
its slice arrow); a quasi-inverse is the composition functor `sliceChartFunctor`. -/
@[blueprint "etale_slice_chart_equivalence"]
def sliceChartEquivalence {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Over U ≌ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
  haveI : (sliceForgetFunctor hX U).IsEquivalence := by
    obtain ⟨η, ε, -⟩ := sliceSiteInverse hX U
    exact Functor.IsEquivalence.mk' (sliceChartFunctor hX U) ε.symm η
  (sliceForgetFunctor hX U).asEquivalence

/-- The functor of `sliceChartEquivalence` is the forgetful functor `sliceForgetFunctor`. -/
theorem sliceChartEquivalence_functor {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (sliceChartEquivalence hX U).functor = sliceForgetFunctor hX U := by
  rfl

/-- The inverse of `sliceChartEquivalence` is isomorphic to the composition functor
`sliceChartFunctor`. -/
theorem sliceChartEquivalence_inverse_iso {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Nonempty ((sliceChartEquivalence hX U).inverse ≅ sliceChartFunctor hX U) := by
  obtain ⟨η, -, -⟩ := sliceSiteInverse hX U
  have i : 𝟭 _ ≅ sliceChartFunctor hX U ⋙ (sliceChartEquivalence hX U).functor := by
    rw [sliceChartEquivalence_functor]
    exact η.symm
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Iso.compInverseIso (H := sliceChartEquivalence hX U) i⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_composite_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_identity_naturality

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and an étale chart U=(V,v), the chart (W,q) over h_V gives an arrow (W,v ∘ q) → U in X_et. Its space map is the map underlying q and its compatibility modification is the identity at each point. -/
@[blueprint "etale_slice_canonical_chart_arrow"]
def sliceChartArrow {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor) :
    sliceChartObj U Q ⟶ U :=
  EtaleSiteHom.ofComponents (sliceMap Q) (fun _ _ => Iso.refl _)
    (fun {_ _} f x => sliceChartArrowNaturality hX U Q f x)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_composite_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_morphism_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and étale chart (V,v), an arrow g in (h_V)_et yields an arrow between the composite charts in X_et. Use the same underlying map and take the image of each compatibility isomorphism of g under the corresponding component functor of v. -/
@[blueprint "etale_slice_whiskered_morphism"]
def sliceChartMorphism {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {Q R : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
    (g : EtaleSiteHom Q R) : sliceChartObj U Q ⟶ sliceChartObj U R :=
  EtaleSiteHom.ofComponents g.φ
    (fun T x => (U.v.app ⟨T⟩).toFunctor.mapIso (g.α T x))
    (private_decl% (sliceChartMorphismNaturality hX U g))

end HodgeAtoms.Stack

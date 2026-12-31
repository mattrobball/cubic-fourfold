module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
universe u
namespace HodgeAtoms

local notation3 "Site(" X ")" => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => B.object)

/-- In the scheme-object étale site a covering sieve can be chosen whose arrows
factor through affine scheme objects. -/
theorem schemeObject_affine_sieve {X : AlgSpace.{u}} (T : Site(X)) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace X).toSchPseudofunctor T,
      ∀ ⦃V : Site(X)⦄ (a : V ⟶ T), S a →
        ∃ (W : Site(X)),  IsAffine W.U ∧ ∃ (p : W ⟶ T) (b : V ⟶ W), b ≫ p = a := by
  let A := (ofAlgSpace X).toSchPseudofunctor
  let j := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  have : j.IsDenseSubsite (schemeObjectSite A) (etaleTopology A) := schemeChartsDense X
  obtain ⟨R, hR, h⟩ := exists_dmAffineChart_sieve (algebraicSpace_isDeligneMumford X) T
  refine ⟨R.functorPullback j, j.cover_lift (schemeObjectSite A) (etaleTopology A)
    (U := T) hR, fun V a ha => ?_⟩
  obtain ⟨W, hW, p, b, hb⟩ := h a.hom ha
  exact ⟨W, hW, InducedCategory.homMk p, InducedCategory.homMk b, j.map_injective hb⟩

end HodgeAtoms

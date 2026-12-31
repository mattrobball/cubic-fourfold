module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# Covering sieves of the scheme-object site push forward to the étale topology

The forgetful functor from scheme-charted étale objects of an algebraic space to its small étale
site takes every covering sieve of the scheme-object site to a covering sieve for the étale
topology of the algebraic space.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `U`, a sieve of the scheme-object site of `(h_U)_et` that covers in the
scheme-object site pushes forward along the forgetful functor to a sieve covering in the étale
topology of `(h_U)_et`. -/
@[blueprint "scheme_object_site_pushforward"]
theorem schemeObjectSite_pushforward (U : AlgSpace.{u})
    {T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace U).toSchPseudofunctor => Q.object)}
    {S : Sieve T} (hS : S ∈ schemeObjectSite (ofAlgSpace U).toSchPseudofunctor T) :
    S.functorPushforward (inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace U).toSchPseudofunctor => Q.object)) ∈
      etaleTopology (ofAlgSpace U).toSchPseudofunctor
        ((inducedFunctor
          (fun Q : SchemeChartEtaleObjectData (ofAlgSpace U).toSchPseudofunctor => Q.object)).obj T) := by
  have hd : (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace U).toSchPseudofunctor => Q.object)).IsDenseSubsite
      (schemeObjectSite (ofAlgSpace U).toSchPseudofunctor)
      (etaleTopology (ofAlgSpace U).toSchPseudofunctor) := schemeChartsDense U
  exact hd.functorPushforward_mem_iff.mpr hS

end HodgeAtoms.Stack

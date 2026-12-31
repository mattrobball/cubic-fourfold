module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.StandardFpqcRefinement
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.family_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_pushforward
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped IsMulCommutative
namespace HodgeAtoms.Stack
universe u v

set_option backward.isDefEq.respectTransparency false in
/-- A jointly surjective étale refinement of an affine scheme chart
induces flat maps of sections covering the prime spectrum. -/
theorem schemeEtaleChart_flat_cover_sections
    {T B : Scheme.{u}} [IsAffine B] (e : B ⟶ T) [Etale e]
    {ι : Type v} (W : ι → Scheme.{u}) [∀ i, IsAffine (W i)]
    (r : ∀ i, W i ⟶ B) [∀ i, Etale (r i)]
    [∀ i, Etale (r i ≫ e)] (hc : ∀ x : B, ∃ i, ∃ y : W i, r i y = x) :
    let O := structureSheaf (schemeStack T).toSchPseudofunctor
    let U := schemeEtaleObj T e
    let V := fun i => schemeEtaleObj T (r i ≫ e)
    ∀ [IsMulCommutative (O.obj.obj (op U))]
      [∀ i, IsMulCommutative (O.obj.obj (op (V i)))],
      ∃ f : ∀ i, V i ⟶ U,
        Sieve.ofArrows V f ∈ etaleTopology (schemeStack T).toSchPseudofunctor U ∧
        (∀ i, (O.obj.map (f i).op).hom.Flat) ∧
        ∀ p : PrimeSpectrum (O.obj.obj (op U)),
          ∃ i, ∃ q : PrimeSpectrum (O.obj.obj (op (V i))),
            PrimeSpectrum.comap (O.obj.map (f i).op).hom q = p := by
  intro O U V hU hV
  let k : ∀ i, Scheme.Etale.mk (r i ≫ e) ⟶ Scheme.Etale.mk e :=
    fun i => MorphismProperty.Over.homMk (r i) rfl trivial
  let f : ∀ i, V i ⟶ U := fun i => ((schemeEtaleComparisonFunctor T).map (k i)).hom
  let γ := (sheafToPresheaf _ _).mapIso (structureSheafComparison (schemeStack T))
  let σ : Γ(B, ⊤) ≃+* O.obj.obj (op U) :=
    (schemeEtaleRingEquiv T e).trans (γ.app (op U)).ringCatIsoToRingEquiv
  let τ : ∀ i, Γ(W i, ⊤) ≃+* O.obj.obj (op (V i)) :=
    fun i => (schemeEtaleRingEquiv T (r i ≫ e)).trans (γ.app (op (V i))).ringCatIsoToRingEquiv
  have hcomp (i : ι) : (O.obj.map (f i).op).hom.comp σ.toRingHom =
      (τ i).toRingHom.comp (r i).appTop.hom := by
    ext x
    have hφ : (f i).φ = AlgSpace.ofScheme.map (r i) := schemeEtaleComparisonFunctor_map_φ T (k i)
    have hn := ConcreteCategory.congr_hom (γ.hom.naturality (f i).op)
      (schemeEtaleRingEquiv T e x)
    refine hn.symm.trans ?_
    exact congrArg (fun z => (γ.app (op (V i))).hom z)
      (schemeEtaleRingEquiv_restrict (f i) (r i) hφ x)
  refine ⟨f, ?_, fun i => ?_, fun p => ?_⟩
  · have h := schemeEtaleComparison_familyCover T (Scheme.Etale.mk e)
      (fun i => Scheme.Etale.mk (r i ≫ e)) k (fun i => inferInstanceAs (Etale (r i)))
      (Set.iUnion_eq_univ_iff.mpr hc)
    have hs := schemeObjectSite_pushforward (AlgSpace.ofScheme.obj T) h
    rw [Sieve.functorPushforward_ofArrows] at hs
    exact hs
  · apply (RingHom.Flat.comp_iff_of_bijective_right (g := σ.toRingHom) σ.bijective).mp
    rw [hcomp]
    exact (r i).flat_appTop.comp (RingHom.Flat.of_bijective (τ i).bijective)
  · obtain ⟨i, q, hq⟩ := Stacks.AlgebraicGeometry.exists_comap_appTop_eq r
      (Set.iUnion_eq_univ_iff.mpr hc) (PrimeSpectrum.comap σ.toRingHom p)
    refine ⟨i, PrimeSpectrum.comap (τ i).symm.toRingHom q, ?_⟩
    apply PrimeSpectrum.comap_injective_of_surjective σ.toRingHom σ.surjective
    rw [← PrimeSpectrum.comap_comp_apply, hcomp, PrimeSpectrum.comap_comp_apply,
      ← PrimeSpectrum.comap_comp_apply (τ i).toRingHom (τ i).symm.toRingHom, RingEquiv.symm_toRingHom_comp_toRingHom]
    exact hq

end HodgeAtoms.Stack

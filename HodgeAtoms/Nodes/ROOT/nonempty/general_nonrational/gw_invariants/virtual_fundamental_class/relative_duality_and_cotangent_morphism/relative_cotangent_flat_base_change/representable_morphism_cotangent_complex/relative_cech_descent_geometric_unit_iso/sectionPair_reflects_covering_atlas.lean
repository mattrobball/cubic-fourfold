module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.sectionPair_canonical_section_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.sectionPair_local_summand

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u

/-- Reflection of covering sieves at Čech degree zero: epimorphy of the
section-pair coproduct comparison along the degree-zero augmentation implies
the sieve covers in the small étale topology. -/
@[blueprint "sectionPair_reflects_covering_atlas"]
theorem sectionPairReflectsCoveringAtlas
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S' : Sieve V) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    letI : HasWeakSheafify
      (etaleTopology (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
      (Type (u + 1)) := (instHasSheafifyType _).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) =>
      (sectionPairFunctor
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
        (algebraicSpace_isDeligneMumford _)).map i.2.1) →
    S' ∈ etaleTopology X.toSchPseudofunctor V := by
  intro D hEpi
  classical
  let n0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let J0 := etaleTopology (ofAlgSpace (D.obj n0)).toSchPseudofunctor
  letI : HasWeakSheafify J0 (Type (u + 1)) := (@instHasSheafifyType _ _ J0).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J0 (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let g0 := relativeCechSourceAugmentation hS f hf a n0
  let SP := sectionPairFunctor g0 hX (algebraicSpace_isDeligneMumford _)
  let descSP : (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) => SP.obj i.1) ⟶ SP.obj V :=
    Sigma.desc fun i => SP.map i.2.1
  haveI : Sheaf.IsLocallySurjective descSP :=
    (Sheaf.isLocallySurjective_iff_epi _).mpr hEpi
  refine etaleTopology_sieve_mem_of_pointSurj (fun {_W} k _hk => etaleSiteHom_isEtale X hX k) (fun v => ?_)
  obtain ⟨PW, s0, pw, hpw⟩ := sectionPairCanonicalSectionAtlas hS f hf a hX V v
  obtain ⟨W', e, i, t, w', ht, hw'⟩ :=
    sectionPairLocalSummand hS f hf a hX V S' hEpi PW s0 pw
  refine ⟨i.1, i.2.1, i.2.2, Points.map t.1.hom w', ?_⟩
  have h1comp : t.1 ≫ i.2.1.φ = e.φ ≫ s0.1 := congrArg Sigma.fst ht
  calc Points.map i.2.1.φ.hom (Points.map t.1.hom w')
      = Points.map (t.1 ≫ i.2.1.φ).hom w' := (pointsMap_comp t.1.hom i.2.1.φ.hom w').symm
    _ = Points.map (e.φ ≫ s0.1).hom w' := by rw [h1comp]
    _ = Points.map s0.1.hom (Points.map e.φ.hom w') :=
        pointsMap_comp e.φ.hom s0.1.hom w'
    _ = Points.map s0.1.hom pw := by rw [hw']
    _ = v := hpw

end HodgeAtoms.Stack

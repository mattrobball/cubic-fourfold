module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cotangent_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.truncated_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.resolution_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.from_triangles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.homology_comp_truncGE
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory

import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.descend_single
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.derived_quotient_iso
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CochainComplex
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

-- The sealed sheaf functors hide the zero maps and homotopy cofibres on differential modules.
set_option backward.isDefEq.respectTransparency false in
seal structureSheafCommRing inducedEtaleRingedToposMorphism RelativeDmCotangentPresentation.cotangentObject in
/-- The obstruction morphisms induce a coherent comparison with the conormal quotient. -/
theorem coneSpecialization_potQuotientEpi
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    ∀ (f : (@Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
        (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
          (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1))
        (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
          (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
            (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose)
        (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
      (_ : IsIso (f.f 0)) (_ : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
      (_ : ((Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution ≫
          DerivedCategory.Q.map f) ≫ E''.morphism ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
        (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
          (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
            (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app _),

    let Q := DerivedCategory.Q (C := DifferentialStackModules W.X)
    let C := dmConormalModule w.left hM.1 hW.1
    let S := DerivedCategory.singleFunctor (DifferentialStackModules W.X) (-1)
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)
    let d := (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
      (𝟙 B.X.toSchPseudofunctor) e E.presentation E''.presentation).val
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app (E''.presentation.cotangentObject hW.1 hB.1)
    let cmp₀ := (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution
    ∀ {X Y : CochainComplex (DifferentialStackModules W.X) ℤ}
      (d₀ : X ⟶ Y)
      (η : Q.obj X ≅ (dmStackDerivedPullback w.left hM.1 hW.1).obj
        (E.presentation.cotangentObject hM.1 hB.1))
      (θ : Q.obj Y ≅ (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (E''.presentation.cotangentObject hW.1 hB.1))
      (_ : Q.map d₀ ≫ θ.hom = η.hom ≫ d ≫ π)
      (ρ : Q.obj (mappingCone d₀) ⟶ S.obj C)
      (_ : Epi (H.map ρ))
      (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → E''.resolution.d i (-1) ≫ g = 0),
      let u := HomologicalComplex.mkHomToSingle g hg
      let e₀ := (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules W.X) (-1)).app P
      let b' := (E''.morphism ≫ π) ≫ θ.inv
      ∃ (ν : StackConormalSurjection w.left N) (m : P ⟶ C)
        (a' : _ ⟶ Q.obj X) (c' : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d₀)) (hw : f ≫ u = 0),
        ConormalSurjectionPresents ν («ε».hom ≫ m) ∧ Epi m ∧
        cmp₀ ≫ a' = (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫ η.inv ∧
        CoherentConeMap f d₀ a' b' c' ∧
        Q.map (mappingCone.descShortComplex (ShortComplex.mk f u hw)) ≫ e₀.inv ≫ S.map m = c' ≫ ρ ∧
        Q.map u ≫ e₀.inv ≫ S.map m = b' ≫ Q.map (mappingCone.inr d₀) ≫ ρ := by
  intro f g zero hf hs hw Q C S H d π cmp₀ X Y d₀ η θ hd ρ hρ hg u e₀ b'
  have := E.boundedBelow
  have := E.boundedAbove
  have := E''.boundedBelow
  have := E''.boundedAbove
  let R := Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
    (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
  have : R.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
  let K : CochainComplex (DifferentialStackModules W.X) ℤ := (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution
  have : K.IsStrictlyGE (-1) := (K.isStrictlyGE_iff _).2 fun i hi =>
    R.map_isZero (E.resolution.isZero_of_isStrictlyGE (-1) i hi)
  have : K.IsStrictlyLE 0 := (K.isStrictlyLE_iff _).2 fun i hi =>
    R.map_isZero (E.resolution.isZero_of_isStrictlyLE 0 i hi)
  let l := (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
    (structureSheafCommRing W.X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution
  have hl : IsIso l := boundedFiniteLocallyFreeCochainComparisonIso _ _
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1) E.resolution (-1) 0
    (fun n h => h.elim (fun hn => E.resolution.isZero_of_isStrictlyGE (-1) n hn)
      (fun hn => E.resolution.isZero_of_isStrictlyLE 0 n hn)) E.finiteLocallyFreeAt
  have ha := isIso_homologyFunctor_zero_dmStackDerivedPullback_map w.left hM.1 hW.1
    ((DerivedCategory.isLE_Q_obj_iff E.resolution 0).mpr (by infer_instance))
    (relativeDmCotangent_isLE E.presentation hM.1 hB.1) E.morphism E.isoH0
  have hb := isIso_epi_homology_comp_truncGEπ E''.morphism (E''.morphism ≫ π) rfl
    ⟨E''.isoH0, E''.epiHMinus1⟩
  obtain ⟨a',c',hw',m,he,hc,hm,eq,eq'⟩ :=
    coneSpecialization_derivedQuotientIso (B := DifferentialStackModules W.X) (K := K)
      f g zero hf hs hg l ((dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism)
      (E''.morphism ≫ π) (d ≫ π) hw η θ hd hb.2 (@IsIso.epi_of_iso _ _ _ _ _ ha)
      (@IsIso.mono_of_iso _ _ _ _ _ hb.1) ρ hρ
  obtain ⟨ν,hν⟩ := exists_conormalSurjection_presents hW.1 hM.1 closed N
    («ε».hom ≫ m) (by infer_instance)
  exact ⟨ν,m,a',c',hw',hν,hm,he,hc,eq,eq'⟩
end HodgeAtoms

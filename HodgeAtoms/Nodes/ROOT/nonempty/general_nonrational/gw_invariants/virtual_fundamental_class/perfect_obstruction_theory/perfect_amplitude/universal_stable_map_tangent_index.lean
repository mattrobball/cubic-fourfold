module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.tangent_etale_resolution
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The derived direct image of the pulled-back tangent coefficient along the universal curve
is quasi-isomorphic to a two-term complex of finite locally free modules, has perfect amplitude
in degrees zero and one, and its formation commutes with base change. -/
@[blueprint "universal_stable_map_tangent_index_two_term"]
theorem universalStableMapTangentIndex
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (hProper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q))
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (TauCeti.Stack.twoFiberProduct.fst p q))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X),
      ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) x) (D : Scheme.{0})
        (d : D ⟶ Spec (.of k)) (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d) :
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let Y' := schemeStack Y.scheme
    let y := schemeStackMap Y.structureMap
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let tangent := (ihom Ω₀).obj (𝟙_ Der[Y'])
    let V := (dmStackDerivedPullback F hY hU).obj tangent
    let K := (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).obj V
    ∃ (A B : DifferentialStackModules M) (δ : A ⟶ B),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) B ∧
      Nonempty (K ≅ DerivedCategory.Q.obj
        (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide))) ∧
      perfectAmplitudeZeroOne M.toSchPseudofunctor
        ((etaleDerivedModuleEquivalence M hM).inverse.obj K) ∧
      ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
        let T' := schemeStack T.left
        let g' : StackInGroupoids.Hom T' M := g.left
        let P := twoFibreProductStack π g'
        let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
        let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
        let hT := schemeStack_isDeligneMumford T.left
        let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
        let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
        let pullbackComp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose
          hY hU hP F r
        IsIso ((dmDerivedBaseChangeComparison π g' hU hM hT hP).app V ≫
          RT.map (pullbackComp.inv.app tangent)) := by
  intro S moduli M U π Y' y Ω Ω₀ tangent V K
  obtain ⟨Sres, hSres, hVres, hAres, hBres, ⟨genA, genB, hgenA, hgenB⟩, ⟨htangent⟩⟩ :=
    exists_tangent_etale_resolution Y hY hS
  -- The fibre hypotheses in the form `twoTermIndexComplex` asks for.
  have hFibre2 : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M),
      ∃ (R : SpaceRep π s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧
          topologicalKrullDim D ≤ 1 ∧
          Limits.IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
            (SheafOfModules.unit D.ringCatSheaf)) := by
    intro k _ _ s
    obtain ⟨R, D, d, e, he, hpre, hgen⟩ := hFibre k s
    refine ⟨R, D, d, e, he, ?_, ?_, ?_⟩
    · haveI := hpre
      infer_instance
    · haveI := hpre
      exact (TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field d).mp
        inferInstance |>.2
    · have hgen1 := hgen k (𝟙 (Spec (.of k)))
      letI : D.Over (Spec (.of k)) := ⟨d⟩
      letI : (Limits.pullback d (𝟙 (Spec (.of k)))).Over (Spec (.of k)) :=
        ⟨Limits.pullback.snd d (𝟙 (Spec (.of k)))⟩
      haveI : (Limits.pullback.fst d (𝟙 (Spec (.of k)))).IsOver (Spec (.of k)) :=
        ⟨by exact Limits.pullback.condition.trans (CategoryTheory.Category.comp_id _)⟩
      have hsub := (AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
        (AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso
          (Limits.pullback.fst d (𝟙 (Spec (.of k))))) 1).mpr hgen1
      have hsub2 := (Equiv.subsingleton_congr
        (AlgebraicGeometry.Scheme.Hom.cohomologyPullbackBaseLinearEquivOfIsIso
          (Limits.pullback.fst d (𝟙 (Spec (.of k)))) k
          (SheafOfModules.unit D.ringCatSheaf) 1).toEquiv).mp hsub
      exact AddCommGrpCat.isZero_iff_subsingleton.mpr hsub2
  -- The stacks over `Spec ℂ` for `twoTermIndexComplex`, inlined at the application.
  have hTT := twoTermIndexComplex (C := ⟨U, π.vcomp moduli.toBase⟩) (M := moduli)
    (Y := Over.mk Y.structureMap)
    (StackOver.Hom.mk' π (fun T x => rfl)) F hU hM hProper hFlatFP hFibre2 Sres hSres
    hVres hAres hBres genA hgenA genB hgenB
  obtain ⟨hPE, hamp, -, -, iA, iB, iV, hbase⟩ := hTT
  -- The pulled-back tangent coefficient is the pull-back of the first term of the resolution.
  have eV : V ≅ (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      ((Sheaf.modulePullback (structureSheafCommRing Y'.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism F hY hU)).obj Sres.X₁) := by
    have := singlePullbackIsIsoOfFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism F hY hU) Sres.X₁ hVres
    exact (dmStackDerivedPullback F hY hU).mapIso htangent.symm ≪≫
      eqToIso (by rw [dmStackDerivedPullback_eq F hY hU]) ≪≫
      asIso (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0
        Sres.X₁)
  have eK := (unboundedTotalDirectImage
    (inducedEtaleRingedToposMorphism π hM hU)).mapIso eV
  have hamp' : perfectAmplitudeZeroOne M.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence M hM).inverse.obj K) := by
    rw [perfectAmplitudeZeroOne_iff] at hamp ⊢
    refine etaleLocalPerfectPresentation_of_iso _ _ _ 0 1 ?_ hamp
    exact (etaleDerivedModuleEquivalence M hM).inverse.mapIso eK.symm
  refine ⟨_, _, _, (hPE Sres.X₂ (Set.mem_insert _ _)).1,
    (hPE Sres.X₃ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1, ⟨eK ≪≫ iV⟩, hamp', ?_⟩
  intro T g T' g' P r πT hT hP RT pullbackComp
  have hbc := (hbase T.left g').1
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hflf := modulePullback_preserves_isFiniteLocallyFree
    (inducedEtaleRingedToposMorphism F hY hU) hVres
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _
    (inducedEtaleRingedToposMorphism r hU hP) _ hflf
  have hbc1 : IsIso ((dmDerivedBaseChangeComparison π g' hU hM hT hP).app
      ((DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
        ((Sheaf.modulePullback (structureSheafCommRing Y'.toSchPseudofunctor)
          (structureSheafCommRing U.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism F hY hU)).obj Sres.X₁))) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (RT.map
      (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism r hU hP) 0 _ ≫
        (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map
          ((etaleModuleCompIso F r hY hU hP).inv.app Sres.X₁))) ?_ hbc
    infer_instance
  have hbcV : IsIso ((dmDerivedBaseChangeComparison π g' hU hM hT hP).app V) :=
    (NatTrans.isIso_app_iff_of_iso _ eV).mpr hbc1
  infer_instance

end HodgeAtoms.Stack

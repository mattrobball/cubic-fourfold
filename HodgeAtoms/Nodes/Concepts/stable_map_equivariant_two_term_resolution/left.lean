module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_extension
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import StacksFrontier.AlgebraicGeometry.ModuleLimits.FiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Perfect.GenericFreeCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.normal_chart_etale_module_preserves_monomorphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.etale_reflects_bundle_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.finite_locally_free_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

open CategoryTheory.Limits SchemeEtaleZariski
set_option backward.isDefEq.respectTransparency false

private theorem finiteLocallyFreeLeftOfShortExactEtale (T : Scheme.{0})
    {S : ShortComplex (DifferentialStackModules (schemeStack T))} (hs : S.ShortExact)
    (h₂ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) S.X₃) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) S.X₁ := by
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree T _ h₂
  obtain ⟨N, hN, ⟨f⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree T _ h₃
  let F := normalChartEtaleModule T
  obtain ⟨g, hg⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree T hM hN).2
    (e.hom ≫ S.g ≫ f.inv)
  have : Epi S.g := hs.epi_g
  have : Epi g := epi_of_normalChartEtaleModule_map_epi g hM hN (by rw [hg]; infer_instance)
  have hk := Stacks.AlgebraicGeometry.isFiniteLocallyFree_kernel_of_epi_of_isFiniteLocallyFree g
    ⟨exists_finite_local_bases T.sheaf M hM⟩ ⟨exists_finite_local_bases T.sheaf N hN⟩
  have hK : Scheme.Modules.isFiniteLocallyFree T (kernel g) := by
    obtain ⟨q, hq, _⟩ := hk.exists_isFiniteLocallyFreeData
    exact ⟨⟨⟨q, hq⟩⟩, Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.isFinitePresentation _ hk⟩
  have : PreservesFiniteColimits (nativeZariskiModuleLift T) :=
    (nativeZariskiModuleLift_exact T).2.2
  have : PreservesFiniteColimits (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism T)) := by
    have := Adjunction.leftAdjoint_preservesColimits
      (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T))
    infer_instance
  have : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (normalChartEtaleModule T))
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  have : F.PreservesMonomorphisms := normalChartEtaleModule_preservesMonomorphisms T
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  have : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  let i : F.obj (kernel g) ≅ S.X₁ := PreservesKernel.iso F g ≪≫
    kernel.mapIso (F.map g) S.g e f (by change (normalChartEtaleModule T).map g ≫ _ = _; rw [hg]; simp) ≪≫
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) hs.fIsKernel
  exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).prop_of_iso i
    (zariskiEtaleModule_isFiniteLocallyFree T ⟨kernel g, hK⟩)

private theorem derivedExtensionMinusOne {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (C D : CochainComplex A ℤ)
    (hC : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (C.X n))
    (hD : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (D.X n))
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D) :
    ∃ (W : A) (p : W ⟶ C.X 0) (q : W ⟶ D.X 0) (i : D.X (-1) ⟶ W) (j : C.X (-1) ⟶ W)
      (hi : i ≫ p = 0) (hj : j ≫ q = 0),
      (ShortComplex.mk i p hi).ShortExact ∧ (ShortComplex.mk j q hj).ShortExact := by
  have bounds (L : CochainComplex A ℤ) (h : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (L.X n)) :
      (L⟦(-1 : ℤ)⟧).IsStrictlyGE 0 ∧ (L⟦(-1 : ℤ)⟧).IsStrictlyLE 1 := by
    rw [CochainComplex.isStrictlyGE_iff, CochainComplex.isStrictlyLE_iff]
    constructor <;> intro n hn <;> exact h (n + -1) (by omega) (by omega)
  obtain ⟨_, _⟩ := bounds C hC
  obtain ⟨_, _⟩ := bounds D hD
  let s := (DerivedCategory.Q (C := A)).commShiftIso (-1 : ℤ)
  obtain ⟨W,p,q,i,j,hi,hj,h₁,h₂,_⟩ := twoTermDerivedExtension (C⟦(-1 : ℤ)⟧) (D⟦(-1 : ℤ)⟧)
    (s.app C ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫ (s.app D).symm)
  exact ⟨W,p,q,i,j,hi,hj,h₁,h₂⟩


set_option cleanup.letToHave false in
/-- On a Deligne–Mumford stack, suppose the double complex of an arrow N → B in degrees −1 and 0 represents a perfect object of amplitude [−1,0]. If B is finite locally free then N is finite locally free. -/
theorem finiteLocallyFreeLeftOfPerfect {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {K : DerivedCategory (DifferentialStackModules X)}
    (hK : PerfectAmplitudeComplex X hX K)
    {N B : DifferentialStackModules X} (d : N ⟶ B)
    (hB : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B)
    (m : DerivedCategory.Q.obj ((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj
      (Arrow.mk d)) ≅ K) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N := by
  obtain ⟨ι, V, v, hv, hcov, hpres⟩ := hK
  refine isFiniteLocallyFree_of_etaleSchemeCover_modulePullback hX N V v hv
    (jointEtaleCharts_coversTop hX V v hv hcov) ?_
  intro i
  obtain ⟨hV, inst, P, hz, hP, ⟨e⟩⟩ := hpres i
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (v i) := by
    refine ⟨(hv i).1, (hv i).2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := (hv i).2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let φ := inducedEtaleRingedToposMorphism (v i) hX hV
  let F := Sheaf.modulePullback.{1} _ _ φ
  obtain ⟨hlim,hcol⟩ := representableFlat_modulePullback_exact (v i) hX hV hflat
  let C := (cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj (Arrow.mk d)
  have hc := isIso_pullbackCochainComparison_of_exact φ C
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  let D := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  let a : DerivedCategory.Q.obj D ≅ DerivedCategory.Q.obj P :=
    (asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ φ).app C)).symm ≪≫
      (dmStackDerivedPullback (v i) hX hV).mapIso m ≪≫ e
  have hd : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (D.X n) := fun n hn hn' =>
    F.map_isZero (HomologicalComplex.isZero_double_X d
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) n hn hn')
  obtain ⟨W,p,q,l,j,hl,hj,s,t⟩ := derivedExtensionMinusOne D P hd hz a
  have hb : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack (V i)).toSchPseudofunctor)) (D.X 0) := by
    change SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack (V i)).toSchPseudofunctor)) (F.obj (C.X 0))
    rw [show C.X 0 = B from cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk d)]
    exact etalePullback_isFiniteLocallyFree hX B hB (V i) (v i)
  have hw := isFiniteLocallyFree_of_shortExact
    (structureSheafCommRing (schemeStack (V i)).toSchPseudofunctor) s (hP (-1) (.inl rfl)) hb
  have hn := finiteLocallyFreeLeftOfShortExactEtale (V i) t hw (hP 0 (.inr rfl))
  change SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack (V i)).toSchPseudofunctor)) (F.obj (C.X (-1))) at hn
  rw [show C.X (-1) = N from cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk d)] at hn
  exact hn

end HodgeAtoms

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detection_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.iso_at_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_functional
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.normal_chart_etale_module_preserves_monomorphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_rank
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits MonoidalCategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "C[" X "]" => DifferentialStackModules (schemeStack X)
local notation "R[" X "]" => TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "V[" X "," x "]" => dmModulePullback (schemeStackMap (show S ⟶ X from (x).left)) D[X] D[S]
local notation "rankOf[" X "," M "," n "]" => EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
  (structureSheafComparison (schemeStack X)).inv).obj M) n
theorem seidelEtaleCokernel (F : SmoothProjectiveComplexVariety)
    {M N : C[F.scheme]} (f : M ⟶ N)
    (hM : SheafOfModules.isFiniteLocallyFree R[F.scheme] M)
    (hN : SheafOfModules.isFiniteLocallyFree R[F.scheme] N)
    (hf : ∀ x : ComplexPoint F.over, Mono (V[F.scheme,x].map f)) :
    Mono f ∧ ∃ Q : FiniteLocallyFreeSheaf F.scheme, Nonempty (Z[F.scheme].obj Q.obj ≅ cokernel f) := by
  have reflectMono {T : Scheme.{0}} {M N : T.Modules}
      (g : M ⟶ N)
      (hM : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf M)
      (hN : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf N)
      (hg : Mono ((normalChartEtaleModule T).map g)) : Mono g := by
    let J := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift T
    let F := Sheaf.modulePullback.{1} _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)
    haveI : J.Faithful :=
      (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful T).2
    have hqcM : SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{0, 1} T).1) (J.obj M) :=
      HodgeAtoms.Stack.nativeZariskiModuleLift_isQuasicoherent M hM
    have hqcN : SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{0, 1} T).1) (J.obj N) :=
      HodgeAtoms.Stack.nativeZariskiModuleLift_isQuasicoherent N hN
    have hm : F.map (J.map (Limits.kernel.ι g)) = F.map (J.map (0 : Limits.kernel g ⟶ M)) := by
      have h1 : (normalChartEtaleModule T).map (Limits.kernel.ι g) =
          (normalChartEtaleModule T).map (0 : Limits.kernel g ⟶ M) := by
        apply (cancel_mono ((normalChartEtaleModule T).map g)).mp
        rw [← Functor.map_comp, ← Functor.map_comp, Limits.kernel.condition, Limits.zero_comp]
      exact h1
    apply CategoryTheory.Abelian.mono_of_kernel_ι_eq_zero g
    apply J.map_injective
    haveI : IsIso (adj.unit.app (J.obj M)) :=
      HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcUnitIsIso T _ hqcM
    haveI : Mono (adj.unit.app (J.obj M)) := inferInstance
    apply (cancel_mono (adj.unit.app (J.obj M))).mp
    change (𝟭 _).map (J.map (Limits.kernel.ι g)) ≫ adj.unit.app (J.obj M) =
      (𝟭 _).map (J.map (0 : Limits.kernel g ⟶ M)) ≫ adj.unit.app (J.obj M)
    rw [adj.unit.naturality, adj.unit.naturality]
    exact congrArg (fun k => adj.unit.app (J.obj (Limits.kernel g)) ≫
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)).map k) hm
  obtain ⟨A,hA,⟨a⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree F.scheme M hM
  obtain ⟨B,hB,⟨b⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree F.scheme N hN
  obtain ⟨d,hd⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree F.scheme hA hB).surjective
    (a.hom ≫ f ≫ b.inv)
  have hd' (x : ComplexPoint F.over) : Mono ((Scheme.Modules.pullback (show S ⟶ F.scheme from x.left)).map d) := by
    let g : S ⟶ F.scheme := x.left
    have hp (U : F.scheme.Modules) (hU : SheafOfModules.isFiniteLocallyFree F.scheme.ringCatSheaf U) :
        SheafOfModules.isFiniteLocallyFree (S).ringCatSheaf ((Scheme.Modules.pullback g).obj U) := by
      let L : FiniteLocallyFreeSheaf F.scheme := ⟨U,hU⟩
      rw [show U = L.obj from rfl,← FiniteLocallyFreeSheaf.pullback_obj_obj]
      exact ((FiniteLocallyFreeSheaf.pullback g).obj L).property
    apply reflectMono _ (hp _ hA) (hp _ hB)
    change Mono ((Scheme.Modules.pullback g ⋙ Z[S]).map d)
    rw [← NatIso.naturality_2 (bigJFixed_pullback_comparison g) d]
    haveI : Mono ((Z[F.scheme] ⋙ V[F.scheme,x]).map d) := by
      change Mono (V[F.scheme,x].map (Z[F.scheme].map d))
      rw [hd,Functor.map_comp,Functor.map_comp]
      haveI := hf x
      infer_instance
    infer_instance
  obtain ⟨hm,hq⟩ := seidelFibreSplit F d hA hB hd'
  haveI : (Z[F.scheme]).PreservesMonomorphisms := normalChartEtaleModule_preservesMonomorphisms F.scheme
  have hdf : Z[F.scheme].map d ≫ b.hom = a.hom ≫ f := by
    rw [hd,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  constructor
  · have he : f = a.inv ≫ Z[F.scheme].map d ≫ b.hom := by rw [hdf,Iso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  · haveI : PreservesFiniteColimits (SchemeEtaleZariski.nativeZariskiModuleLift F.scheme) :=
      (SchemeEtaleZariski.nativeZariskiModuleLift_exact F.scheme).2.2
    haveI : PreservesFiniteColimits (Sheaf.modulePullback.{1} _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism F.scheme)) := by
      have := Adjunction.leftAdjoint_preservesColimits
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism F.scheme))
      infer_instance
    haveI : PreservesFiniteColimits (Z[F.scheme]) := inferInstanceAs
      (PreservesFiniteColimits (SchemeEtaleZariski.nativeZariskiModuleLift F.scheme ⋙
        Sheaf.modulePullback.{1} _ _ (SchemeEtaleZariski.etaleZariskiRingedToposMorphism F.scheme)))
    haveI : (Z[F.scheme]).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
    exact ⟨⟨cokernel d,hq⟩,⟨(PreservesCokernel.iso (Z[F.scheme]) d) ≪≫
      cokernel.mapIso _ f a b hdf⟩⟩

theorem seidelEtaleDetect (F : SmoothProjectiveComplexVariety)
    {M N : C[F.scheme]} (f : M ⟶ N)
    (hM : SheafOfModules.isFiniteLocallyFree R[F.scheme] M)
    (hN : SheafOfModules.isFiniteLocallyFree R[F.scheme] N)
    (hf : ∀ x : ComplexPoint F.over, Mono (V[F.scheme,x].map f))
    {r₁ r₀ : ℕ} (h₁ : rankOf[F.scheme,M,r₁]) (h₀ : rankOf[F.scheme,N,r₀])
    (K : FiniteLocallyFreeSheaf F.scheme) (hr : (r₀ : ℤ) - r₁ = K.rank (genericPoint F.scheme))
    {B : C[F.scheme]} (e : B ≅ cokernel f) (a : Z[F.scheme].obj K.obj ⟶ B)
    (h : ∀ (x : ComplexPoint F.over) (φ : (Scheme.Modules.pullback (show S ⟶ F.scheme from x.left)).obj K.obj ⟶ 𝟙_ (S).Modules),
      ∃ ψ : V[F.scheme,x].obj B ⟶ Z[S].obj (𝟙_ (S).Modules),
        V[F.scheme,x].map a ≫ ψ =
          (bigJFixed_pullback_comparison (show S ⟶ F.scheme from x.left)).inv.app K.obj ≫ Z[S].map φ) :
    IsIso a := by
  obtain ⟨hm,Q,⟨q⟩⟩ := seidelEtaleCokernel F f hM hN hf
  have hq := seidelDetectionRank F f h₁ h₀ Q q
  let j := e ≪≫ q.symm
  obtain ⟨u,hu⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree F.scheme
    K.property Q.property).surjective (a ≫ j.hom)
  have hi : IsIso u := by
    apply seidelIsoAtPoints F K Q u
    intro x
    let g : S ⟶ F.scheme := x.left
    let P (L : FiniteLocallyFreeSheaf F.scheme) : FiniteLocallyFreeSheaf S :=
      ⟨(Scheme.Modules.pullback g).obj L.obj,by
        rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
        exact ((FiniteLocallyFreeSheaf.pullback g).obj L).property⟩
    have hp (L) : P L = (FiniteLocallyFreeSheaf.pullback g).obj L :=
      ObjectProperty.FullSubcategory.ext (FiniteLocallyFreeSheaf.pullback_obj_obj g L).symm
    let U := P K
    let W := P Q
    refine seidelPointFunctional U W ((Scheme.Modules.pullback g).map u) ?_ ?_
    · have const (L : FiniteLocallyFreeSheaf F.scheme) (y : F.scheme) :
          L.rank y = L.rank (genericPoint F.scheme) := by
        obtain ⟨r,h⟩ := QRR.exists_isConstantRank F L
        exact ((FiniteLocallyFreeSheaf.isConstantRank_iff L r).mp h y).trans
          (((FiniteLocallyFreeSheaf.isConstantRank_iff L r).mp h _).symm)
      dsimp only [U,W]
      rw [hp,hp,FiniteLocallyFreeSheaf.rank_pullback_apply,FiniteLocallyFreeSheaf.rank_pullback_apply,
        const K,const Q]
      exact Int.ofNat_injective (hr.symm.trans hq)
    · intro φ
      obtain ⟨ψ,hψ⟩ := h x φ
      let t := bigJFixed_pullback_comparison g
      have hunit : SheafOfModules.isFiniteLocallyFree (S).ringCatSheaf (𝟙_ (S).Modules) := by
        constructor <;> infer_instance
      obtain ⟨v,hv⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S W.property
        hunit).surjective (t.hom.app Q.obj ≫ V[F.scheme,x].map j.inv ≫ ψ)
      refine ⟨v,?_⟩
      apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S U.property hunit).injective
      rw [Functor.map_comp,hv]
      have ht : Z[S].map ((Scheme.Modules.pullback g).map u) ≫ t.hom.app Q.obj =
          t.hom.app K.obj ≫ V[F.scheme,x].map (Z[F.scheme].map u) := t.hom.naturality u
      rw [← Category.assoc,ht,hu,Category.assoc,← Category.assoc _ _ ψ,← Functor.map_comp,Category.assoc,
        Iso.hom_inv_id,Category.comp_id,hψ]
      exact Iso.hom_inv_id_assoc (t.app K.obj) _
  rw [← show Z[F.scheme].map u ≫ j.inv = a by rw [hu,Category.assoc,Iso.hom_inv_id,Category.comp_id]]
  infer_instance
end HodgeAtoms

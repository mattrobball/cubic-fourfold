module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.def.def.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.Concepts.line_euler_coeff_change
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.Topology.FiberBundle.Trivialization
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.VectorBundle.Basic

public section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- The Euler class of the chosen complex-orientation Thom class is the same for a complex
line bundle core and for the point-indexed core of its fibre bundle: the identity fibrewise
map pulls the chosen Thom class of the core back to that of the point-indexed core, since
both restrict to the same generator on each fibre (the preferred charts are the identity). -/
private theorem eulerClass_choose_pointIndexedCore_eq {B ι : Type} [TopologicalSpace B]
    (Z : VectorBundleCore ℂ B ℂ ι) :
    (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (TauCeti.pointIndexedCore ℂ ℂ Z.Fiber)).Fiber (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique
          (TauCeti.pointIndexedCore ℂ ℂ Z.Fiber)).exists) :
      (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) =
    (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) :
      (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) := by
  classical
  let Zp := TauCeti.pointIndexedCore ℂ ℂ Z.Fiber
  let ZrZ := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z
  let ZrP := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zp
  let φ : ∀ b : B, ZrP.Fiber b ≃L[ℝ] ZrZ.Fiber b := fun b => ContinuousLinearEquiv.refl ℝ ℂ
  have hφapply : ∀ (b : B) (v : ZrP.Fiber b), φ b v = v := fun b v => rfl
  have hcoordZ : ∀ (i j : ι) (x : B) (v : ℂ), ZrZ.coordChange i j x v = Z.coordChange i j x v :=
    fun _ _ _ _ => rfl
  have hcoordP : ∀ (i j : B) (x : B) (v : ℂ), ZrP.coordChange i j x v = Zp.coordChange i j x v :=
    fun _ _ _ _ => rfl
  have hindexZ : ∀ b : B, ZrZ.indexAt b = Z.indexAt b := fun _ => rfl
  have hindexP : ∀ b : B, ZrP.indexAt b = b :=
    fun b => TauCeti.pointIndexedCore_indexAt ℂ ℂ Z.Fiber b
  have hindexZp : ∀ b : B, Zp.indexAt b = b :=
    fun b => TauCeti.pointIndexedCore_indexAt ℂ ℂ Z.Fiber b
  have hZpdef : Zp = TauCeti.pointIndexedCore ℂ ℂ Z.Fiber := rfl
  have hZrZdef : ZrZ = HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z := rfl
  have hbaseZ : ∀ i : ι, ZrZ.baseSet i = Z.baseSet i := fun _ => rfl
  have hbaseP : ∀ i : B, ZrP.baseSet i = Zp.baseSet i := fun _ => rfl
  have hφ : Continuous (fun v : Bundle.TotalSpace ℂ ZrP.Fiber =>
      Bundle.TotalSpace.mk' ℂ v.proj (φ v.proj v.snd)) := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨?_, ?_⟩
    · exact (FiberBundle.continuous_proj ℂ ZrP.Fiber).continuousAt
    · have hp1 : p ∈ (ZrP.localTriv p.proj).source := by
        have hmem : p.proj ∈ ZrP.baseSet p.proj := by
          have h := ZrP.mem_baseSet_at p.proj
          rwa [hindexP] at h
        exact (ZrP.localTriv p.proj).mem_source.2 hmem
      have hcont : ContinuousAt (fun q => ((ZrP.localTriv p.proj) q).2) p :=
        continuous_snd.continuousAt.comp
          ((ZrP.localTriv p.proj).continuousOn.continuousAt
            ((ZrP.localTriv p.proj).open_source.mem_nhds hp1))
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [(ZrP.localTriv p.proj).open_source.mem_nhds hp1,
        (FiberBundle.continuous_proj ℂ ZrP.Fiber).continuousAt.preimage_mem_nhds
          ((ZrZ.isOpen_baseSet (Z.indexAt p.proj)).mem_nhds (ZrZ.mem_baseSet_at p.proj))]
        with q hq1 hq2
      set b := q.proj with hbdef
      set a := p.proj with hadef
      have hbZ : b ∈ ZrZ.baseSet (Z.indexAt a) := hq2
      have hbP_a : b ∈ ZrP.baseSet a := (ZrP.localTriv a).mem_source.1 hq1
      have hbP_b : b ∈ ZrP.baseSet b := by
        have h := ZrP.mem_baseSet_at b
        rwa [hindexP] at h
      have hbZ_b : b ∈ ZrZ.baseSet (Z.indexAt b) := ZrZ.mem_baseSet_at b
      have hw : ((ZrP.localTriv a) q).2 = ZrP.coordChange b a b q.snd := by
        simp only [VectorBundleCore.localTriv_apply, hindexP]
        rfl
      have hqsnd : q.snd = ZrP.coordChange a b b (((ZrP.localTriv a) q).2) := by
        rw [hw]
        have hx : b ∈ ZrP.baseSet b ∩ ZrP.baseSet a ∩ ZrP.baseSet b := by
          simp only [Set.mem_inter_iff]
          exact ⟨⟨hbP_b, hbP_a⟩, hbP_b⟩
        have hcomp := ZrP.coordChange_comp b a b b hx q.snd
        have hself : ZrP.coordChange b b b q.snd = q.snd :=
          ZrP.coordChange_self b b hbP_b q.snd
        exact hself.symm.trans hcomp.symm
      have hcollapse : ZrP.coordChange a b b (((ZrP.localTriv a) q).2) =
          ZrZ.coordChange (Z.indexAt a) (Z.indexAt b) b (((ZrP.localTriv a) q).2) := by
        simp only [hcoordP, hZpdef, hcoordZ, TauCeti.pointIndexedCore_coordChange,
          VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
          ContinuousLinearEquiv.coe_coe]
        exact Z.localTriv_coordChange_eq _ _ ⟨hbZ, hbZ_b⟩ _
      have htarget : ((trivializationAt ℂ ZrZ.Fiber a)
            (Bundle.TotalSpace.mk' ℂ b (φ b q.snd))).2 =
          ZrZ.coordChange (Z.indexAt b) (Z.indexAt a) b q.snd := by
        simp only [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
          VectorBundleCore.localTriv_apply, hφapply, hindexZ]
      have hxZ : b ∈ ZrZ.baseSet (Z.indexAt a) ∩ ZrZ.baseSet (Z.indexAt b) ∩
          ZrZ.baseSet (Z.indexAt a) := by
        simp only [Set.mem_inter_iff]
        exact ⟨⟨hbZ, hbZ_b⟩, hbZ⟩
      have heq : ((ZrP.localTriv a) q).2 =
          ((trivializationAt ℂ ZrZ.Fiber a)
            (Bundle.TotalSpace.mk' ℂ b (φ b q.snd))).2 := by
        calc ((ZrP.localTriv a) q).2
            = ZrZ.coordChange (Z.indexAt b) (Z.indexAt a) b
                (ZrZ.coordChange (Z.indexAt a) (Z.indexAt b) b (((ZrP.localTriv a) q).2)) :=
              ((ZrZ.coordChange_comp (Z.indexAt a) (Z.indexAt b) (Z.indexAt a) b hxZ _).trans
                (ZrZ.coordChange_self (Z.indexAt a) b hbZ _)).symm
          _ = ZrZ.coordChange (Z.indexAt b) (Z.indexAt a) b q.snd := by
              rw [← hcollapse, ← hqsnd]
          _ = ((trivializationAt ℂ ZrZ.Fiber a)
                (Bundle.TotalSpace.mk' ℂ b (φ b q.snd))).2 := htarget.symm
      exact heq.symm
  have hι : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  have hreadOf : ∀ {ι' : Type} (W : VectorBundleCore ℂ B ℂ ι') (i : ι') (b : B)
      (hb : b ∈ ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).localTriv i).baseSet),
      ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).localTriv i).mapOrientation
        (Fin 2) hb (show Orientation ℝ ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).Fiber b) (Fin 2) from Complex.basisOneI.orientation) =
        Complex.basisOneI.orientation := by
    intro ι' W i b hb
    rw [Bundle.Trivialization.mapOrientation_apply]
    let f : ℂ ≃ₗ[ℝ] ℂ :=
      ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).localTriv i).linearEquivAt ℝ b hb
    have hf : ∀ v, f v = W.coordChange (W.indexAt b) i b v := fun v => rfl
    have hfc : (f : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (f 1) := by
      refine LinearMap.ext fun v => ?_
      change f v = f 1 * v
      rw [hf, hf]
      have h := (W.coordChange (W.indexAt b) i b).map_smul v (1 : ℂ)
      simpa [mul_comm] using h
    have hc : f 1 ≠ 0 := f.map_ne_zero_iff.2 one_ne_zero
    refine (Orientation.map_eq_iff_det_pos Complex.basisOneI.orientation f hι).2 ?_
    rw [hfc, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hc
  let oOf : ∀ {ι' : Type} (W : VectorBundleCore ℂ B ℂ ι'),
      TauCeti.VectorBundleOrientation ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).Fiber (Fin 2) :=
    fun W => ⟨fun _ => Complex.basisOneI.orientation, fun b =>
      Filter.Eventually.of_forall fun x hx =>
        (hreadOf W _ x hx).trans
          (hreadOf W _ b (FiberBundle.mem_baseSet_trivializationAt' b)).symm⟩
  let Ggen : (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ) :=
    (let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
        ContinuousLinearEquiv.ofFinrankEq
          (Complex.finrank_real_complex.trans
            (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)
      let bE : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
        (PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift
      let d : ℝ :=
        Matrix.det (LinearMap.toMatrix Complex.basisOneI bE L.toLinearEquiv.toLinearMap)
      let s : ℂ := if 0 < d then 1 else -1
      s • (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ))).symm (1 : ℂ))
  have hgen : Submodule.span ℂ {Ggen} = ⊤ := by
    show Submodule.span ℂ {((if 0 < Matrix.det
        (LinearMap.toMatrix Complex.basisOneI
          ((PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift)
          (ContinuousLinearEquiv.ofFinrankEq (Complex.finrank_real_complex.trans
            (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)).toLinearEquiv.toLinearMap)
        then (1 : ℂ) else -1) •
      (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ))).symm (1 : ℂ))} = ⊤
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by split_ifs <;> norm_num))]
    exact (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
      (OpenPartialHomeomorph.refl ℂ)
      (Set.mem_univ (0 : ℂ))).symm.span_singleton_apply_eq_top_iff.2 Ideal.span_singleton_one
  have hchoose : ∀ {ι' : Type} (W : VectorBundleCore ℂ B ℂ ι'),
      Classical.choose (complexCoeffOrientationThomClass_exists_unique W).exists =
        (oOf W).thomClassOfModel hι Complex.basisOneI.orientation Ggen := by
    intro ι' W
    refine (complexCoeffOrientationThomClass_exists_unique W).unique
      (Classical.choose_spec (complexCoeffOrientationThomClass_exists_unique W).exists) ?_
    refine ⟨(oOf W).isThomClass_thomClassOfModel hι Complex.basisOneI.orientation hgen, ?_⟩
    intro i b hb
    have hb' : b ∈ ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).localTriv i).baseSet := hb
    have h := (oOf W).singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
      (hι := hι) (ω := Complex.basisOneI.orientation) (g := Ggen)
      ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) W).localTriv i) hb'
      (hreadOf W i b hb')
    rw [ContinuousLinearEquiv.complZeroPairIso_hom] at h
    exact h
  have hpull : TopPair.singularCohomologyMap
        (TauCeti.thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (Module.finrank ℝ ℂ)
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) =
      Classical.choose (complexCoeffOrientationThomClass_exists_unique Zp).exists := by
    rw [hchoose Z, hchoose Zp]
    exact TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClassOfModel
      hι (oOf Z) (oOf Zp) Complex.basisOneI.orientation Ggen hφ (fun b => by
        show Orientation.map (Fin 2) (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv
            Complex.basisOneI.orientation = Complex.basisOneI.orientation
        simp only [(show (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv =
            LinearEquiv.refl ℝ ℂ from rfl), Orientation.map_refl, Equiv.refl_apply])
  have heuler := CategoryTheory.ConcreteCategory.congr_hom (TauCeti.eulerClass_thomPairMapOfFiberwise_id
    (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) hφ (Module.finrank ℝ ℂ))
    (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists)
  have happly : (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ ZrP.Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Zp).exists) =
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ ZrZ.Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) := by
    rw [← hpull]
    exact heuler
  exact congrArg (fun x => Complex.finrank_real_complex ▸ x) happly

/-- The complex Euler value is independent of using the original bundle core or
its point-indexed core. -/
theorem eulerClass_choose_pointIndexedCore_eq_public {B ι : Type} [TopologicalSpace B]
    (Z : VectorBundleCore ℂ B ℂ ι) :
    (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (TauCeti.pointIndexedCore ℂ ℂ Z.Fiber)).Fiber (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique
          (TauCeti.pointIndexedCore ℂ ℂ Z.Fiber)).exists) :
      (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) =
    (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) :
      (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
  eulerClass_choose_pointIndexedCore_eq Z

/-- Span-model complexification of the integral first Chern class of the stage-two Borel
associated line bundle equals the equivariant first Chern class. -/
theorem integralLineFirstChernClass_spanModel_eq_eulerClass_choose
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ (borelApproximation Y 2)).1).inv ≫
          (singularCoefficientChange (Int.castRingHom ℂ) (borelApproximation Y 2)).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (borelApproximation Y 2)).1)).hom).hom
        (integralLineFirstChernClass (borelApproximation Y 2) ℂ
          (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2).Fiber
          (Module.finrank_self ℂ))) =
      -equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont := by
  classical
  rw [equivariantFirstChernClass_eq_neg_eulerClass_choose, neg_neg]
  have hLHS : ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℤ (borelApproximation Y 2)).1).inv ≫
            (singularCoefficientChange (Int.castRingHom ℂ) (borelApproximation Y 2)).1.2 2 ≫
            (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
              (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ (borelApproximation Y 2)).1)).hom).hom
          (integralLineFirstChernClass (borelApproximation Y 2) ℂ
            (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2).Fiber
            (Module.finrank_self ℂ))) =
        singularCohomologyULiftEquiv ℂ (TopCat.of (borelApproximation Y 2)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ)
              (TopCat.of (borelApproximation Y 2))).1.2 2
            (TauCeti.lineFirstChernClass ℂ
              (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2).Fiber
              (Module.finrank_self ℂ))) := by
    rw [integralLineFirstChernClass_eq]
    have hZ : ∀ x, ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ (TopCat.of (borelApproximation Y 2))).1).inv.hom x =
        (singularCohomologyULiftEquiv ℤ (TopCat.of (borelApproximation Y 2)) 2).symm x :=
      fun x => rfl
    have hC : ∀ x, ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ (TopCat.of (borelApproximation Y 2))).1).hom.hom x =
        singularCohomologyULiftEquiv ℂ (TopCat.of (borelApproximation Y 2)) 2 x :=
      fun x => rfl
    have hcancel : (singularCohomologyULiftEquiv ℤ (TopCat.of (borelApproximation Y 2)) 2).symm
          ((singularCohomologyULiftEquiv ℤ (TopCat.of (borelApproximation Y 2)) 2)
            (TauCeti.lineFirstChernClass ℂ
              (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2).Fiber
              (Module.finrank_self ℂ))) =
        TauCeti.lineFirstChernClass ℂ
          (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2).Fiber
          (Module.finrank_self ℂ) :=
      LinearEquiv.symm_apply_apply _ _
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hZ, hcancel]
    exact hC _
  rw [hLHS, ← complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass,
    eulerClass_choose_pointIndexedCore_eq]
  apply eq_of_heq
  refine HEq.trans (eqRec_heq_self _ _) ?_
  apply HEq.symm
  apply HEq.trans
  · exact eqRec_heq_self _ _
  · exact eqRec_heq_self _ _
end HodgeAtoms

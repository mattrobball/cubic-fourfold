module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Analysis.Analytic.Order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import Mathlib.Data.Finsupp.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index.effective_cartier_dual_section_frame_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index.local_unit_times_equation_support_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index.curve_inverse_chart_unit_times_germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_iso_evaluation_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens Filter Topology
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The analytified dual ideal line bundle has a continuous section with finite zero set and
holomorphic local expressions in complex-orientation-compatible frames. -/
@[blueprint "effective_divisor_section_analytic_data"]
theorem effectiveDivisorSectionAnalyticData
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    let hCartier : I.IsEffectiveCartier :=
      (I.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hx, g, hg, hIg⟩ := hI x
        refine ⟨U, hx, g, ?_, hIg⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let D := analyticDivisorOfEffectiveCartier C I hI
    let Z := generalAnalyticLineBundle C hCartier.toInvertibleSheaf.dual
    letI : ∀ x : ComplexPoint C, Module ℝ (Z.Fiber x) := fun _ => inferInstanceAs (Module ℝ ℂ)
    letI : ∀ x : ComplexPoint C, IsScalarTower ℝ ℂ (Z.Fiber x) :=
      fun _ => inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
    letI : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
    let o : TauCeti.VectorBundleOrientation ℂ Z.Fiber (Fin (1 + 1)) :=
      (TauCeti.VectorBundleOrientation.complex ℂ Z.Fiber).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
    let e1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
    let φ : ComplexPoint C → OpenPartialHomeomorph (ComplexPoint C) ℂ :=
      fun z => (ComplexPoint.localChart C 1 z).trans
        (e1.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl ℂ))
    ∃ (s : (x : ComplexPoint C) → Z.Fiber x)
      (hs : Continuous fun x : ComplexPoint C => (⟨x, s x⟩ : Bundle.TotalSpace ℂ Z.Fiber))
      (hZfin : {x | s x = 0}.Finite)
      (e : ComplexPoint C → Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := Z.Fiber)))
      (heLinear : ∀ z, (e z).IsLinear ℝ),
      (∀ z, s z = 0 → z ∈ (φ z).source) ∧
      (∀ z, s z = 0 → z ∈ (e z).baseSet) ∧
      (∀ z, s z = 0 → ∀ᶠ x in nhds z, ∀ hx : x ∈ (e z).baseSet,
        (e z).mapOrientation (Fin (1 + 1)) hx (o x) = Complex.basisOneI.orientation) ∧
      (∀ z, s z = 0 → AnalyticAt ℂ
        (fun y => (e z ⟨(φ z).symm y, s ((φ z).symm y)⟩).2) (φ z z)) ∧
      hZfin.toFinset = D.val.support ∧
      (∀ z ∈ hZfin.toFinset, (analyticOrderNatAt
        (fun y => (e z ⟨(φ z).symm y, s ((φ z).symm y)⟩).2) (φ z z) : ℤ) = D.val z) := by
  intro hCartier D Z o e1 φ
  let N := hCartier.toInvertibleSheaf.dual
  have hN : N.obj = I.sheaf.dual := by
    show (hCartier.toInvertibleSheaf.dual).obj = I.sheaf.dual
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  let σterm : Γ(I.sheaf.dual, ⊤) :=
    (I.sheaf.ihomObjEquiv (SheafOfModules.unit C.left.ringCatSheaf) ⊤).symm
      (SheafOfModules.Hom.over I.sheafι ⊤)
  obtain ⟨U, g, hpU, hg, hIg, htop, hD⟩ := analyticDivisorEquations C I hI
  let a : TopCat.of (ComplexPoint C) ⟶ C.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski C⟩
  have ha : ∀ z, a z = Point.underlying (Point.map (𝟙 C) z) := by
    intro z
    simp [a, Point.map_id]
  haveI : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology C.left)
      (Opens.grothendieckTopology (ComplexPoint C)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map a
    · exact coverPreserving_opens_map a
  obtain ⟨φ_eval, hφ_eval⟩ := exists_pointwiseEvaluationSheafMorphism C 1
  let φ_ring : C.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology C.left)
        (Opens.grothendieckTopology (ComplexPoint C))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 1 → ℂ) (ComplexPoint C))) :=
    (sheafCompose (Opens.grothendieckTopology C.left)
      (forget₂ CommRingCat RingCat)).map φ_eval
  have hφ_ring : ∀ (Uo : C.left.Opens) (s : Γ(C.left, Uo))
      (z : ComplexPoint C) (hz : a z ∈ Uo),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin 1 → ℂ) _ (op ((Opens.map a).obj Uo))
        (φ_ring.hom.app (op Uo) s) ⟨z, hz⟩ = Point.evaluate Uo s (Point.map (𝟙 C) z) := by
    intro Uo s z hz
    change TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin 1 → ℂ) _
      (op ((Opens.map a).obj Uo)) (φ_eval.hom.app (op Uo) s) ⟨z, hz⟩ =
        Point.evaluate Uo s (Point.map (𝟙 C) z)
    rw [Point.map_id]
    exact hφ_eval Uo s z hz
  obtain ⟨τ, hτcont, hτcoord⟩ :=
    generalAnalyticLineBundle_evaluateSection C 1 N a ha φ_ring hφ_ring ⊤ (hN.symm ▸ σterm)
  let j : ComplexPoint C → ((Opens.map a).obj ⊤) := fun x => ⟨x, trivial⟩
  let s : (x : ComplexPoint C) → Z.Fiber x := fun x => τ (j x)
  have hscont : Continuous fun x : ComplexPoint C =>
      (⟨x, s x⟩ : Bundle.TotalSpace ℂ Z.Fiber) := by
    have hjcont : Continuous j := continuous_id.subtype_mk _
    exact hτcont.continuous.comp hjcont
  have key : ∀ p : ComplexPoint C,
      p ∈ (φ p).source ∧
      AnalyticAt ℂ (fun y => ((Z.localTrivAt p) ⟨(φ p).symm y, s ((φ p).symm y)⟩).2) (φ p p) ∧
      (analyticOrderNatAt (fun y => ((Z.localTrivAt p) ⟨(φ p).symm y, s ((φ p).symm y)⟩).2)
        (φ p p) : ℤ) = D.val p ∧
      (s p = 0 ↔ D.val p ≠ 0) := by
    intro p
    let V0 : C.left.Opens :=
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X (Z.indexAt p)
    let W : C.left.Opens := (U p).1 ⊓ V0
    have hpV : p.underlying ∈ V0 := by
      have h2 : p ∈ (generalAnalyticLineBundle C N).baseSet (Z.indexAt p) :=
        Z.mem_baseSet_at p
      rw [generalAnalyticLineBundle_baseSet] at h2
      exact h2
    have hpW : p.underlying ∈ W := TopologicalSpace.Opens.mem_inf.mpr ⟨hpU p, hpV⟩
    have hc : (φ p) p = ComplexPoint.localChart C 1 p p 0 := by
      show ((ComplexPoint.localChart C 1 p).trans
          ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).toHomeomorph.transOpenPartialHomeomorph
            (OpenPartialHomeomorph.refl ℂ))) p = _
      simp
    have hq : ∀ z : ℂ, (φ p).symm z =
        (ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z) := by
      intro z
      show (((ComplexPoint.localChart C 1 p).trans
          ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).toHomeomorph.transOpenPartialHomeomorph
            (OpenPartialHomeomorph.refl ℂ))).symm) z = _
      simp
      exact rfl
    have hpφ : p ∈ (φ p).source := by
      have hsrc := ComplexPoint.mem_localChart_source C 1 p
      show p ∈ ((ComplexPoint.localChart C 1 p).trans
          ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).toHomeomorph.transOpenPartialHomeomorph
            (OpenPartialHomeomorph.refl ℂ))).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hsrc, by simp⟩
    have hev : ∀ᶠ z in 𝓝 ((φ p) p),
        (ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z) ∈ Point.overOpen W := by
      have hcont : ContinuousAt (⇑(φ p).symm) ((φ p) p) :=
        (φ p).continuousAt_symm ((φ p).map_source hpφ)
      have hmem : ∀ᶠ z in 𝓝 ((φ p) p), (φ p).symm z ∈ Point.overOpen W := by
        refine hcont.preimage_mem_nhds ((Point.isOpen_overOpen W).mem_nhds ?_)
        rw [(φ p).left_inv hpφ]
        exact hpW
      filter_upwards [hmem] with z hz
      rwa [hq z] at hz
    have hg' : IsSMulRegular Γ(C.left, U p) (g p) := by
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      exact (mem_nonZeroDivisors_iff.mp (hg p)).1 y (by simpa [smul_eq_mul] using hy)
    let e' : SheafOfModules.free (R := C.left.ringCatSheaf.over V0) PUnit.{1} ≅
        I.sheaf.dual.over V0 :=
      hN ▸ ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso (Z.indexAt p))
    obtain ⟨u, hu, heq⟩ := effectiveCartierDualSectionFrameCoordinate I hg' (hIg p) e'
    have htransport : ∀ (M : C.left.Modules) (hM : M = I.sheaf.dual) (s : Γ(I.sheaf.dual, ⊤))
        (eM : SheafOfModules.free (R := C.left.ringCatSheaf.over V0) PUnit.{1} ≅ M.over V0),
        C.left.presheaf.map (homOfLE (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0)).op
            (Scheme.Modules.trivializationCoordinate M eM (infLERight ⊤ V0)
              (M.presheaf.map (infLELeft ⊤ V0).op (hM.symm ▸ s))) =
        C.left.presheaf.map (homOfLE (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0)).op
            (Scheme.Modules.trivializationCoordinate I.sheaf.dual (hM ▸ eM) (infLERight ⊤ V0)
              ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V0).op s)) := by
      intro M hM s eM
      subst hM
      rfl
    have hAW := htransport N.obj hN σterm
      ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso (Z.indexAt p))
    obtain ⟨hv, hgw, hv0, hprod⟩ := curveInverseChartUnitTimesGerm C p W hpW
      (C.left.presheaf.map (homOfLE (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0)).op
        (Scheme.Modules.trivializationCoordinate I.sheaf.dual e' (infLERight ⊤ V0)
          ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V0).op σterm)))
      (C.left.presheaf.map (homOfLE (inf_le_left : W ≤ (U p).1)).op (g p)) u hu heq
    rw [← hc] at hv hgw hv0 hprod
    have hG : (fun z : ℂ => Point.evaluate (U p).1 (g p)
          ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z))) =ᶠ[𝓝 ((φ p) p)]
        (fun z : ℂ => Point.evaluate W
          (C.left.presheaf.map (homOfLE (inf_le_left : W ≤ (U p).1)).op (g p))
          ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z))) := by
      filter_upwards [hev] with z hz
      exact Point.evaluate_res inf_le_left (g p) _ hz
    have hf : (fun y : ℂ => ((Z.localTrivAt p) ⟨(φ p).symm y, s ((φ p).symm y)⟩).2) =ᶠ[𝓝 ((φ p) p)]
        (fun z : ℂ => Point.evaluate W
          (C.left.presheaf.map (homOfLE (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0)).op
            (Scheme.Modules.trivializationCoordinate I.sheaf.dual e' (infLERight ⊤ V0)
              ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V0).op σterm)))
          ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z))) := by
      filter_upwards [hev] with z hz
      have hzV : (ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z) ∈
          Z.baseSet (Z.indexAt p) := by
        have h2 : (ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z) ∈
            (generalAnalyticLineBundle C N).baseSet (Z.indexAt p) := by
          rw [generalAnalyticLineBundle_baseSet]
          exact (TopologicalSpace.Opens.mem_inf.mp hz).2
        exact h2
      have hcoord := hτcoord (Z.indexAt p)
        (j ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z))) hzV
      simp only [Point.map_id] at hcoord
      have hcoord' : ((Z.localTrivAt p)
            ⟨(φ p).symm z, s ((φ p).symm z)⟩).2 =
          Point.evaluate (⊤ ⊓ V0)
            (Scheme.Modules.trivializationCoordinate N.obj
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso
                (Z.indexAt p))
              (infLERight ⊤ V0)
              (N.obj.presheaf.map (infLELeft ⊤ V0).op (hN.symm ▸ σterm)))
            ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z)) := by
        rw [hq z, ← VectorBundleCore.localTrivAt_def]
        exact hcoord
      rw [hcoord']
      exact (Point.evaluate_res (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0) _ _ hz).trans
        (congrArg (fun sec => Point.evaluate W sec _) hAW)
    have h := hf.trans (hprod.trans ((Filter.EventuallyEq.refl _ _).mul hG.symm))
    have hGan : AnalyticAt ℂ (fun z : ℂ => Point.evaluate (U p).1 (g p)
        ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z))) ((φ p) p) :=
      (analyticAt_congr hG).mpr hgw
    have hf_an : AnalyticAt ℂ (fun y : ℂ =>
        ((Z.localTrivAt p) ⟨(φ p).symm y, s ((φ p).symm y)⟩).2) ((φ p) p) :=
      (analyticAt_congr h).mpr (hv.mul hGan)
    have hDconv : D.val p = (analyticOrderNatAt (fun z : ℂ => Point.evaluate (U p).1 (g p)
        ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z))) ((φ p) p) : ℤ) := by
      rw [hc]
      exact hD p
    have hunit := localUnitTimesEquation_support_order (Finsupp.single () (D.val p))
      (fun _ : Unit => (φ p) p)
      (fun _ : Unit => fun y : ℂ => ((Z.localTrivAt p) ⟨(φ p).symm y, s ((φ p).symm y)⟩).2)
      (fun _ : Unit => fun z : ℂ => Point.evaluate (U p).1 (g p)
        ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z)))
      (fun _ : Unit => fun z : ℂ => Point.evaluate W u
        ((ComplexPoint.localChart C 1 p).symm (fun _ : Fin 1 => z)))
      (fun _ => hGan) (fun _ => hv) (fun _ => hv0) (fun _ => h)
      (fun _ => by rw [hc]; exact htop p)
      (fun q => by
        have hq1 : q = () := Subsingleton.elim q ()
        subst hq1
        simp only [Finsupp.single_eq_same]
        exact hDconv)
    have hord := hunit.2.1 ()
    have hzero := hunit.2.2.1 ()
    simp only [Finsupp.single_eq_same] at hord hzero
    have hfc : ((Z.localTrivAt p)
        ⟨(φ p).symm ((φ p) p), s ((φ p).symm ((φ p) p))⟩).2 = s p := by
      rw [(φ p).left_inv hpφ]
      exact congrArg Prod.snd (Z.localTrivAt_apply (⟨p, s p⟩ : Z.TotalSpace))
    refine ⟨hpφ, hf_an, hord, ?_⟩
    rw [← hfc]
    exact hzero
  have hset : {x : ComplexPoint C | s x = 0} = ↑(D.val.support) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff]
    exact (key x).2.2.2
  have hZfin : {x : ComplexPoint C | s x = 0}.Finite := by
    rw [hset]
    exact D.val.support.finite_toSet
  have h5 : hZfin.toFinset = D.val.support := by
    ext x
    rw [Set.Finite.mem_toFinset]
    simp only [Set.mem_ofPred_eq, Finsupp.mem_support_iff]
    exact (key x).2.2.2
  have heLin : ∀ z, (Z.localTrivAt z).IsLinear ℝ := by
    intro z
    haveI : (Z.localTrivAt z).IsLinear ℂ :=
      inferInstanceAs ((Z.localTriv (Z.indexAt z)).IsLinear ℂ)
    exact Bundle.Trivialization.isLinear_restrictScalars ℝ ℂ (Z.localTrivAt z)
  refine ⟨s, hscont, hZfin, fun p => Z.localTrivAt p, heLin, ?_, ?_, ?_, ?_, h5, ?_⟩
  · intro z _
    exact (key z).1
  · intro z _
    exact Z.mem_localTrivAt_baseSet z
  · intro z _
    exact Filter.Eventually.of_forall fun x hx =>
      TauCeti.VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation
        (by simp) (Z.localTriv (Z.indexAt z)) hx
  · intro z _
    exact (key z).2.1
  · intro z _
    exact (key z).2.2.1

end HodgeAtoms

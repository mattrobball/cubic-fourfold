module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

@[expose] public section

open AlgebraicGeometry Bundle CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A section with nonzero evaluated coordinates defines a holomorphic local frame. -/
@[blueprint "analytic_tensor_product_frames_tensor_frames_specific"]
theorem analyticTensorProductFrames_tensorFramesSpecific
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (U : Y.left.Opens) (v : Γ(N.obj, U)) :
    let X := ComplexPoint Y
    let C := generalAnalyticLineBundle Y N
    letI : C.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y N).1 d
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
    let W : Opens X := ⟨Point.overOpen U, Point.isOpen_overOpen U⟩
    let c (x : X) : ℂ :=
      let j := C.indexAt x
      Point.evaluate (U ⊓ t.X j)
        (Scheme.Modules.trivializationCoordinate N.obj (t.iso j)
          (infLERight U (t.X j)) (N.obj.presheaf.map (infLELeft U (t.X j)).op v)) x
    (∀ x : W, c x.1 ≠ 0) →
      ∃ s : LocalFrame d X C.Fiber W,
        ∀ x : W, (C.localTriv (C.indexAt x) ⟨x.1, s.toSection x⟩).2 = c x.1 := by
  classical
  dsimp only
  intro hc
  let X := ComplexPoint Y
  let C := generalAnalyticLineBundle Y N
  let : C.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y N).1 d
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
  let W : Opens X := ⟨Point.overOpen U, Point.isOpen_overOpen U⟩
  let g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ := fun i j =>
    (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose
  have hg : ∀ i j,
      N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) =
        (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
          N.obj.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) :=
    fun i j => (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
        (infLERight (t.X i) (t.X j))).exists.choose_spec
  let coord (j : t.I) : Γ(Y.left, U ⊓ t.X j) :=
    Scheme.Modules.trivializationCoordinate N.obj (t.iso j)
      (infLERight U (t.X j)) (N.obj.presheaf.map (infLELeft U (t.X j)).op v)
  let c (x : X) : ℂ := Point.evaluate (U ⊓ t.X (C.indexAt x)) (coord (C.indexAt x)) x
  let toSec (x : W) : C.Fiber x.1 := (C.localTriv (C.indexAt x.1)).symm x.1 (c x.1)
  have hcoord_change : ∀ (i j : t.I) (z : X),
      z ∈ Point.overOpen U → z ∈ Point.overOpen (t.X i) → z ∈ Point.overOpen (t.X j) →
      Point.evaluate (U ⊓ t.X j) (coord j) z =
        Point.evaluate (t.X i ⊓ t.X j) (g i j) z * Point.evaluate (U ⊓ t.X i) (coord i) z := by
    intro i j z hU hi hj
    let V : Y.left.Opens := U ⊓ (t.X i ⊓ t.X j)
    have hVU : V ≤ U := inf_le_left
    have hVi : V ≤ t.X i := inf_le_right.trans inf_le_left
    have hVj : V ≤ t.X j := inf_le_right.trans inf_le_right
    have hVUi : V ≤ U ⊓ t.X i := le_inf hVU hVi
    have hVUj : V ≤ U ⊓ t.X j := le_inf hVU hVj
    have hVij : V ≤ t.X i ⊓ t.X j := inf_le_right
    let vV : Γ(N.obj, V) := N.obj.presheaf.map (homOfLE hVU).op v
    let ci : Γ(Y.left, V) := Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (homOfLE hVi) vV
    let cj : Γ(Y.left, V) := Scheme.Modules.trivializationCoordinate N.obj (t.iso j) (homOfLE hVj) vV
    let gV : Γ(Y.left, V) :=
      Y.left.presheaf.map (homOfLE hVij).op (g i j : Γ(Y.left, t.X i ⊓ t.X j))
    have hgen_i : N.obj.presheaf.map (homOfLE hVi).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) =
        gV • N.obj.presheaf.map (homOfLE hVj).op
          (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) := by
      have hL : N.obj.presheaf.map (homOfLE hVi).op
          (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) =
          N.obj.presheaf.map (homOfLE hVij).op
            (N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso i))) := by
        rw [← Functor.map_comp_apply, ← op_comp]; rfl
      have hR : N.obj.presheaf.map (homOfLE hVj).op
          (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) =
          N.obj.presheaf.map (homOfLE hVij).op
            (N.obj.presheaf.map (infLERight (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso j))) := by
        rw [← Functor.map_comp_apply, ← op_comp]; rfl
      rw [hL, hg i j, Scheme.Modules.map_smul, ← hR]
    have hvV_eq : vV = (ci * gV) • N.obj.presheaf.map (homOfLE hVj).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) := by
      calc vV = ci • N.obj.presheaf.map (homOfLE hVi).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso i)) :=
            Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
              N.obj (t.iso i) (homOfLE hVi) vV
        _ = ci • (gV • N.obj.presheaf.map (homOfLE hVj).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso j))) := by rw [hgen_i]
        _ = (ci * gV) • N.obj.presheaf.map (homOfLE hVj).op
              (Scheme.Modules.trivializationGenerator N.obj (t.iso j)) := (mul_smul ci gV _).symm
    have hcj_eq : cj = ci * gV := by
      dsimp only [cj]
      conv_lhs => rw [hvV_eq]
      rw [LinearEquiv.map_smul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one]
    have hci_res : Y.left.presheaf.map (homOfLE hVUi).op (coord i) = ci := by
      rw [← Scheme.Modules.trivializationCoordinate_map, ← Functor.map_comp_apply, ← op_comp]; rfl
    have hcj_res : Y.left.presheaf.map (homOfLE hVUj).op (coord j) = cj := by
      rw [← Scheme.Modules.trivializationCoordinate_map, ← Functor.map_comp_apply, ← op_comp]; rfl
    have hzV : z ∈ Point.overOpen V := ⟨hU, hi, hj⟩
    let ev := (Point.evaluationHom V ⟨z, hzV⟩).hom
    have hev_i : Point.evaluate (U ⊓ t.X i) (coord i) z = ev ci := by
      rw [Point.evaluate_res hVUi _ _ hzV, hci_res, Point.evaluationHom_apply]
    have hev_j : Point.evaluate (U ⊓ t.X j) (coord j) z = ev cj := by
      rw [Point.evaluate_res hVUj _ _ hzV, hcj_res, Point.evaluationHom_apply]
    have hev_g : Point.evaluate (t.X i ⊓ t.X j) (g i j) z = ev gV := by
      rw [Point.evaluate_res hVij _ _ hzV, Point.evaluationHom_apply]
    rw [hev_j, hev_i, hev_g, hcj_eq, map_mul, mul_comm]
  have htoSec_coord : ∀ (j : t.I) (x : W), x.1 ∈ C.baseSet j →
      (C.localTriv j ⟨x.1, toSec x⟩).2 = Point.evaluate (U ⊓ t.X j) (coord j) x.1 := by
    intro j x hxj
    let i := C.indexAt x.1
    have hxi : x.1 ∈ C.baseSet i := C.mem_baseSet_at x.1
    have hb : x.1 ∈ (C.localTriv i).baseSet ∧ x.1 ∈ (C.localTriv j).baseSet :=
      ⟨by rw [← VectorBundleCore.baseSet_at]; exact hxi,
       by rw [← VectorBundleCore.baseSet_at]; exact hxj⟩
    change (C.localTriv j ⟨x.1, (C.localTriv i).symm x.1 (c x.1)⟩).2 = _
    rw [← Bundle.Trivialization.coordChangeL_apply (R := ℂ) (C.localTriv i) (C.localTriv j) hb,
      VectorBundleCore.localTriv_coordChange_eq (Z := C) (i := i) (j := j) hb]
    have hC : C = topologicalLineBundleOnPoints Y N.obj t := generalAnalyticLineBundle_eq Y N
    rw [hC]
    change Point.evaluate (t.X i ⊓ t.X j) (g i j) x.1 * c x.1 = _
    have hi' : x.1 ∈ Point.overOpen (t.X i) := by
      have : C.baseSet i = Point.overOpen (t.X i) := generalAnalyticLineBundle_baseSet Y N i
      rw [← this]; exact hxi
    have hj' : x.1 ∈ Point.overOpen (t.X j) := by
      have : C.baseSet j = Point.overOpen (t.X j) := generalAnalyticLineBundle_baseSet Y N j
      rw [← this]; exact hxj
    exact (hcoord_change i j x.1 x.2 hi' hj').symm
  have htoSec_at : ∀ x : W, (C.localTriv (C.indexAt x.1) ⟨x.1, toSec x⟩).2 = c x.1 :=
    fun x => htoSec_coord (C.indexAt x.1) x (C.mem_baseSet_at x.1)
  let : ∀ x, AddCommGroup (C.Fiber x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
  let extSec : Unit → (x : X) → C.Fiber x := fun _ x => if hx : x ∈ W then toSec ⟨x, hx⟩ else 0
  have hframe :
      @IsLocalFrameOn ℂ inferInstance _ inferInstance inferInstance _ inferInstance
        𝓘(ℂ, Fin d → ℂ) X inferInstance inferInstance ℂ inferInstance inferInstance
        C.Fiber inferInstance (fun _ => Module.addCommMonoidToAddCommGroup ℂ)
        inferInstance inferInstance inferInstance Unit ω extSec (W : Set X) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hnz : toSec ⟨x, hx⟩ ≠ 0 := by
        intro h0
        have h1 := htoSec_at ⟨x, hx⟩
        let e := (C.localTriv (C.indexAt x)).linearEquivAt ℂ x (C.mem_baseSet_at x)
        have h2 : e (toSec ⟨x, hx⟩) = c x := h1
        rw [h0, map_zero] at h2
        exact hc ⟨x, hx⟩ h2.symm
      rw [Fintype.linearIndependent_iff]
      intro f hf u
      simp only [Fintype.sum_unique] at hf
      have hxW : x ∈ W := hx
      have hsec : extSec () x = toSec ⟨x, hxW⟩ := by
        change (if h : x ∈ W then toSec ⟨x, h⟩ else 0) = toSec ⟨x, hxW⟩
        simp only [hxW, ↓reduceDIte]
        rfl
      rw [hsec] at hf
      have hf0 : f () = 0 := (smul_eq_zero.mp hf).resolve_right hnz
      cases u
      exact hf0
    · intro x hx w _
      let e := (C.localTriv (C.indexAt x)).linearEquivAt ℂ x (C.mem_baseSet_at x)
      have h1 : e (toSec ⟨x, hx⟩) = c x := htoSec_at ⟨x, hx⟩
      have hxW : x ∈ W := hx
      have hsec : extSec () x = toSec ⟨x, hxW⟩ := by
        change (if h : x ∈ W then toSec ⟨x, h⟩ else 0) = toSec ⟨x, hxW⟩
        simp only [hxW, ↓reduceDIte]
        rfl
      have hEq : (e w / c x) • extSec () x = w := by
        apply e.injective
        rw [hsec]
        refine (e.map_smul (e w / c x) (toSec ⟨x, hxW⟩)).trans ?_
        rw [h1, smul_eq_mul, div_mul_cancel₀ _ (hc ⟨x, hx⟩)]
      rw [← hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
    · intro _ x hx
      apply ContMDiffAt.contMDiffWithinAt
      let j := C.indexAt x
      have hxj : x ∈ C.baseSet j := C.mem_baseSet_at x
      have : MemTrivializationAtlas (C.localTriv j) := ⟨Set.mem_range_self j⟩
      have hsrc : Bundle.TotalSpace.mk' ℂ (E := C.Fiber) x (extSec () x) ∈
          (C.localTriv j).source :=
        (C.mem_localTriv_source j _).mpr hxj
      rw [(C.localTriv j).contMDiffAt_iff
        (f := fun y : X => Bundle.TotalSpace.mk' ℂ (E := C.Fiber) y (extSec () y)) hsrc]
      refine ⟨contMDiffAt_id, ?_⟩
      have heval_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
          (fun y : X => Point.evaluate (U ⊓ t.X j) (coord j) y) x := by
        rw [contMDiffAt_iff_source]
        have hxsource := ComplexPoint.mem_localChart_source Y d x
        have ha := ComplexPoint.analyticAt_localChart_symm_evaluate Y d x
          ((ComplexPoint.localChart Y d x).map_source hxsource) (U ⊓ t.X j) (coord j)
          (by
            rw [OpenPartialHomeomorph.left_inv _ hxsource]
            exact ⟨hx, by
              have hbase : C.baseSet j = Point.overOpen (t.X j) :=
                generalAnalyticLineBundle_baseSet Y N j
              rw [hbase] at hxj
              exact hxj⟩)
        have hm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
            (fun v => Point.evaluate (U ⊓ t.X j) (coord j) ((ComplexPoint.localChart Y d x).symm v))
            (ComplexPoint.localChart Y d x x) := ha.contDiffAt.contMDiffAt
        have hchart : extChartAt 𝓘(ℂ, Fin d → ℂ) x =
            (ComplexPoint.localChart Y d x).toPartialEquiv := by
          simp only [extChartAt, OpenPartialHomeomorph.extend,
            modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
          rfl
        rw [hchart]
        exact hm.contMDiffWithinAt
      refine heval_at.congr_of_eventuallyEq ?_
      have hopen : IsOpen ((W : Set X) ∩ C.baseSet j) := W.isOpen.inter (C.isOpen_baseSet j)
      filter_upwards [hopen.mem_nhds ⟨hx, hxj⟩] with y ⟨hyW, hyj⟩
      have hyW' : y ∈ W := hyW
      have hsec_y : extSec () y = toSec ⟨y, hyW'⟩ := by
        change (if h : y ∈ W then toSec ⟨y, h⟩ else 0) = toSec ⟨y, hyW'⟩
        simp only [hyW', ↓reduceDIte]
        rfl
      change (C.localTriv j ⟨y, extSec () y⟩).2 = _
      rw [hsec_y]
      exact htoSec_coord j ⟨y, hyW'⟩ hyj
  exact ⟨⟨toSec, hframe⟩, htoSec_at⟩

end HodgeAtoms

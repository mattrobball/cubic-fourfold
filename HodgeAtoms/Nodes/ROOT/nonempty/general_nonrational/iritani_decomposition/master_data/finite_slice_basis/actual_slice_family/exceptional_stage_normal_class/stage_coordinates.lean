module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_frames
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Coordinates of the section induced on a finite Borel stage

An invariant section of an equivariant line bundle `L → Y` induces a section of the associated line
bundle over the finite Borel stage `E_s ×_T Y`. Its coordinates in the standard frames are the
coordinates of the original section, read in the affine sections of the stage.
-/

public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "E[" s "]" => Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
  (s : ℕ)

variable (σ : ∀ y, L y)

/-- The coordinate of the induced section in the frame of index `a`. -/
private noncomputable def stageCoordinate (a : Fin (s + 1) × Y) (q : borelApproximation Y s) : ℂ :=
  (trivializationAt ℂ L a.2 ⟨(stageUnit a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2,
    σ ((stageUnit a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2)⟩).2

omit [ContinuousSMul ℂˣ Y] [∀ y, Module ℂ (L y)] [VectorBundle ℂ ℂ L] in
private theorem stageCoordinate_mk (a : Fin (s + 1) × Y) (e : E[s]) (y : Y) (ha : e.val a.1 ≠ 0) :
    stageCoordinate L s σ a (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) =
      (trivializationAt ℂ L a.2 ⟨(stageUnit a.1 e)⁻¹ • y, σ ((stageUnit a.1 e)⁻¹ • y)⟩).2 := by
  let q : borelApproximation Y s := TauCeti.BalancedProduct.mk ℂˣ e y
  have h := stageUnit_inv_smul_eq s a.1 (Quotient.out q).1 e (Quotient.out q).2 y
    (Quotient.out_eq q) ha
  exact congrArg (fun z ↦ (trivializationAt ℂ L a.2 ⟨z, σ z⟩).2) h

/-- The affine section of index `i` meets every point of the chart `e_i ≠ 0`. -/
private theorem exists_affineSection_eq (i : Fin (s + 1)) (e : E[s]) (y : Y) (he : e.val i ≠ 0) :
    ∃ v : Fin s → ℂ, affineSection Y s i (v, (stageUnit i e)⁻¹ • y) =
      (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) := by
  refine ⟨i.removeNth ((stageUnit i e)⁻¹ • e).val, ?_⟩
  refine Eq.trans ?_ (TauCeti.BalancedProduct.mk_smul_left (stageUnit i e)⁻¹ e
    ((stageUnit i e)⁻¹ • y)|>.trans ?_)
  · refine congrArg (fun w : E[s] ↦ (TauCeti.BalancedProduct.mk ℂˣ w
      ((stageUnit i e)⁻¹ • y) : borelApproximation Y s)) (Subtype.ext ?_)
    have h1 : ((stageUnit i e)⁻¹ • e).val i = 1 := by
      show (((stageUnit i e)⁻¹ : ℂˣ) : ℂ) * e.val i = 1
      rw [← coe_stageUnit i e he, Units.inv_mul]
    exact (congrArg (fun z ↦ i.insertNth z (i.removeNth ((stageUnit i e)⁻¹ • e).val)) h1.symm).trans
      (i.insertNth_self_removeNth _)
  · rw [inv_inv, smul_inv_smul]

omit [VectorBundle ℂ ℂ L] in
private theorem stageCoordinate_affineSection (a : Fin (s + 1) × Y) (p : (Fin s → ℂ) × Y) :
    stageCoordinate L s σ a (affineSection Y s a.1 p) = (trivializationAt ℂ L a.2 ⟨p.2, σ p.2⟩).2 := by
  let w : Fin (s + 1) → ℂ := a.1.insertNth 1 p.1
  have hw1 : w a.1 = 1 := a.1.insertNth_apply_same (α := fun _ ↦ ℂ) 1 p.1
  have hw : w ≠ 0 := fun h ↦ one_ne_zero (hw1.symm.trans (congrFun h a.1))
  have hu : stageUnit a.1 (⟨w, hw⟩ : E[s]) = 1 := by
    ext
    rw [coe_stageUnit _ _ (hw1.trans_ne one_ne_zero)]
    exact hw1
  refine (stageCoordinate_mk L s σ a ⟨w, hw⟩ p.2 (by simp [hw1])).trans ?_
  rw [hu, inv_one]
  exact congrArg (fun z ↦ (trivializationAt ℂ L a.2 ⟨z, σ z⟩).2) (one_smul _ _)

omit [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] in
private theorem continuousLinearMapAt_section (y₀ z : Y) (hz : z ∈ (trivializationAt ℂ L y₀).baseSet) :
    (trivializationAt ℂ L y₀).continuousLinearMapAt ℂ z (σ z) =
      (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2 := by
  rw [(trivializationAt ℂ L y₀).continuousLinearMapAt_apply ℂ,
    (trivializationAt ℂ L y₀).coe_linearMapAt]
  exact ite_eq_left hz

/-- **The section induced on a finite Borel stage.** Let `σ` be an invariant section of an
equivariant line bundle `L` over a complex manifold `Y` with `ℂˣ`-action, whose coordinates in the
preferred trivializations are holomorphic with nonzero derivative at each zero. Suppose the stage
`E_s ×_T Y` is a complex manifold for which the affine sections are local isomorphisms. Then the
associated line bundle has a section whose coordinates in the standard frames are holomorphic with
nonzero derivative at each zero, and which vanishes at `[e, y]` exactly when `σ` vanishes at `y`. -/
theorem exists_stage_coordinates {m N : ℕ} [ChartedSpace (Fin m → ℂ) Y]
    [ChartedSpace (Fin N → ℂ) (borelApproximation Y s)]
    (hinv : ∀ (t : ℂˣ) (y : Y), ρ t y (σ y) = σ (t • y))
    (hhol : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
      (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet)
    (hreg : ∀ y₀, ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
      mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (haff : ∀ i : Fin (s + 1), IsLocalDiffeomorph (N := borelApproximation Y s)
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) 𝓘(ℂ, Fin N → ℂ) ω (affineSection Y s i)) :
    let Z := borelAssociatedLineBundle Y L ρ h₁ hₘ hc s
    ∃ κ : Fin (s + 1) × Y → borelApproximation Y s → ℂ,
      (∀ a, ContMDiffOn 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ) ω (κ a) (Z.baseSet a)) ∧
      (∀ a b, ∀ q ∈ Z.baseSet a ∩ Z.baseSet b, Z.coordChange a b q (κ a q) = κ b q) ∧
      (∀ a, ∀ q ∈ Z.baseSet a, κ a q = 0 → mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ) (κ a) q ≠ 0) ∧
      ∀ a e y, (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) ∈ Z.baseSet a →
        (κ a (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) = 0 ↔ σ y = 0) := by
  intro Z
  have hzero (y₀ z : Y) (hz : z ∈ (trivializationAt ℂ L y₀).baseSet) :
      (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2 = 0 ↔ σ z = 0 := by
    rw [← continuousLinearMapAt_section L σ y₀ z hz]
    constructor
    · intro h
      rw [← (trivializationAt ℂ L y₀).symmL_continuousLinearMapAt (R := ℂ) hz (σ z), h, map_zero]
    · intro h
      rw [h, map_zero]
  have hinv0 (t : ℂˣ) (y : Y) : σ (t • y) = 0 ↔ σ y = 0 := by
    have h (t : ℂˣ) (y : Y) (h0 : σ y = 0) : σ (t • y) = 0 := by
      rw [← hinv, h0, map_zero]
    refine ⟨fun h0 ↦ ?_, h t y⟩
    have := h t⁻¹ (t • y) h0
    rwa [inv_smul_smul] at this
  have hpoint (a : Fin (s + 1) × Y) (q : borelApproximation Y s) (hq : q ∈ Z.baseSet a) :
      ∃ (v : Fin s → ℂ) (z : Y), z ∈ (trivializationAt ℂ L a.2).baseSet ∧
        affineSection Y s a.1 (v, z) = q := by
    induction q using TauCeti.BalancedProduct.ind with
    | _ e y =>
      obtain ⟨ha, hya⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc s a e y).1 hq
      obtain ⟨v, hv⟩ := exists_affineSection_eq s a.1 e y ha
      exact ⟨v, _, hya, hv⟩
  have hκ (a : Fin (s + 1) × Y) (q : borelApproximation Y s) (hq : q ∈ Z.baseSet a) :
      ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ) ω (stageCoordinate L s σ a) q := by
    obtain ⟨v, z, hz, rfl⟩ := hpoint a q hq
    let A : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s a.1
    have hl : IsLocalDiffeomorphAt (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) 𝓘(ℂ, Fin N → ℂ) ω A
      (v, z) := haff a.1 (v, z)
    show ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ) ω (stageCoordinate L s σ a) (A (v, z))
    have h1 : ContMDiffAt (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) 𝓘(ℂ) ω
        (fun p : (Fin s → ℂ) × Y ↦ (trivializationAt ℂ L a.2 ⟨p.2, σ p.2⟩).2)
        (hl.localInverse (A (v, z))) := by
      rw [hl.localInverse_left_inv hl.localInverse_mem_target]
      exact ContMDiffAt.comp (g := fun w ↦ (trivializationAt ℂ L a.2 ⟨w, σ w⟩).2)
        (f := (Prod.snd : (Fin s → ℂ) × Y → Y)) (v, z)
        ((hhol a.2).contMDiffAt ((trivializationAt ℂ L a.2).open_baseSet.mem_nhds hz))
        contMDiffAt_snd
    refine (h1.comp _ hl.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with q' hq'
    refine (congrArg (stageCoordinate L s σ a) hq').symm.trans ?_
    exact stageCoordinate_affineSection L s σ a _
  refine ⟨stageCoordinate L s σ, fun a q hq ↦ (hκ a q hq).contMDiffWithinAt, fun a b q hq ↦ ?_,
    fun a q hq h0 h ↦ ?_, fun a e y hq ↦ ?_⟩
  · induction q using TauCeti.BalancedProduct.ind with
    | _ e y =>
      obtain ⟨ha, hya⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc s a e y).1 hq.1
      obtain ⟨hb, hyb⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc s b e y).1 hq.2
      have hr : (stageUnit a.1 e * (stageUnit b.1 e)⁻¹) • (stageUnit a.1 e)⁻¹ • y =
          (stageUnit b.1 e)⁻¹ • y := by
        rw [smul_smul]
        congr 1
        rw [mul_comm (stageUnit a.1 e), mul_assoc, mul_inv_cancel, mul_one]
      rw [stageCoordinate_mk L s σ a e y ha, stageCoordinate_mk L s σ b e y hb]
      refine (stage_coordChange L ρ h₁ hₘ hc s a b e y _ ha hb).trans ?_
      rw [← continuousLinearMapAt_section L σ a.2 _ hya,
        (trivializationAt ℂ L a.2).symmL_continuousLinearMapAt (R := ℂ) hya, hinv]
      refine (continuousLinearMapAt_section L σ b.2 _ (hr ▸ hyb)).trans ?_
      exact congrArg (fun z ↦ (trivializationAt ℂ L b.2 ⟨z, σ z⟩).2) hr
  · obtain ⟨v, z, hz, rfl⟩ := hpoint a q hq
    let A : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s a.1
    have hl : IsLocalDiffeomorphAt (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) 𝓘(ℂ, Fin N → ℂ) ω A
      (v, z) := haff a.1 (v, z)
    have h0' : σ z = 0 := (hzero a.2 z hz).1
      ((stageCoordinate_affineSection L s σ a (v, z)).symm.trans h0)
    refine hreg a.2 z hz h0' ?_
    have hi : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ))
        (fun w : Y ↦ (v, w)) z :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have ha : MDifferentiableAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin N → ℂ)
        (A ∘ fun w : Y ↦ (v, w)) z :=
      (hl.mdifferentiableAt (by simp)).comp z hi
    have hκ' : MDifferentiableAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ) (stageCoordinate L s σ a)
        ((A ∘ fun w : Y ↦ (v, w)) z) :=
      (hκ a _ hq).mdifferentiableAt (by simp)
    have h' : mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ) (stageCoordinate L s σ a)
        ((A ∘ fun w : Y ↦ (v, w)) z) = 0 := h
    have he : (fun w ↦ (trivializationAt ℂ L a.2 ⟨w, σ w⟩).2) =
        stageCoordinate L s σ a ∘ (A ∘ fun w : Y ↦ (v, w)) :=
      funext fun w ↦ (stageCoordinate_affineSection L s σ a (v, w)).symm
    rw [he, mfderiv_comp z hκ' ha, h']
    ext w
    rfl
  · obtain ⟨ha, hya⟩ := (mem_stage_baseSet L ρ h₁ hₘ hc s a e y).1 hq
    rw [stageCoordinate_mk L s σ a e y ha, hzero a.2 _ hya]
    exact hinv0 _ y

end HodgeAtoms

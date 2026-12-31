module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.complex_valued_forms_is_smooth_form
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Alternating.Alternatization
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.fibreWedge_unit

/-! # The wedge product of complex-valued smooth differential forms: the shuffle sum on the fibres,
finite-dimensional real normed spaces, applied pointwise to the smooth sections `A^k(M;ℂ)` of the
node `complex_valued_forms`. -/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v w





/-- The wedge product of complex-valued smooth differential forms, with its algebra laws.

The forms are the elements of `A k = (HodgeAtoms.complexValuedForms I M).1 k`, the complex vector
space `A^k(M;ℂ)` of the node `complex_valued_forms`. By the node
`complex_valued_forms_is_smooth_form`, `A k` is exactly the Tau Ceti type `SmoothForm I M ℂ k` of
smooth `ℂ`-valued `k`-forms, and the product is the provider `TauCeti.SmoothForm.wedgeWith` for
the coefficient pairing `ContinuousLinearMap.mul ℝ ℂ` of complex multiplication: `α` and `β` are
transported to smooth forms, wedged there (its smoothness being the provider's closure theorem,
not reproved here) and transported back, giving complex-bilinear maps
`w k l : A k →ₗ[ℂ] A l →ₗ[ℂ] A (k + l)` (the bilinearity read on the shuffle-sum formula of the
node `fibre_wedge`). The value at a point `x` is `HodgeAtoms.fibreWedge` of the values: the fibre
wedge is by definition Tau Ceti's `wedgeMul`, which is the paired wedge for multiplication, and
the smooth paired wedge evaluates through the pointwise paired wedge (the tangent space
`TangentSpace I x` is by definition the model space `E`, a finite-dimensional real normed
space). What remains is the packaging of the algebra laws of the graded algebra `⨁ k, A k`:
associativity, the constant function `1` as two-sided unit, graded commutativity, read pointwise
from the fibre lemmas `fibre_wedge_associative`, `fibre_wedge_unit` and
`fibre_wedge_graded_commutative`. The laws are stated on evaluations, re-indexing tuples along
`k + l + m = k + (l + m)`, `0 + l = l`, `k + 0 = k`, `k + l = l + k`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra"]
noncomputable def HodgeAtoms.wedgeAlgebra
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    let A := (HodgeAtoms.complexValuedForms I M).1
    { w : ∀ k l : ℕ, A k →ₗ[ℂ] A l →ₗ[ℂ] A (k + l) //
      (∀ (k l : ℕ) (α : A k) (β : A l) (x : M),
        ((w k l α β : A (k + l)) : ∀ x : M, TangentSpace I x [⋀^Fin (k + l)]→L[ℝ] ℂ) x =
          (HodgeAtoms.fibreWedge E).1
            ((α : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x)
            ((β : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] ℂ) x)) ∧
      (∀ (k l m : ℕ) (α : A k) (β : A l) (γ : A m) (x : M)
          (v : Fin (k + l + m) → TangentSpace I x),
        ((w (k + l) m (w k l α β) γ : A (k + l + m)) :
            ∀ x : M, TangentSpace I x [⋀^Fin (k + l + m)]→L[ℝ] ℂ) x v =
          ((w k (l + m) α (w l m β γ) : A (k + (l + m))) :
            ∀ x : M, TangentSpace I x [⋀^Fin (k + (l + m))]→L[ℝ] ℂ) x
            (fun i => v (Fin.cast (Nat.add_assoc k l m).symm i))) ∧
      (∃ one : A 0,
        (∀ x : M, ((one : A 0) : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) x =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℂ)) ∧
        (∀ (l : ℕ) (β : A l) (x : M) (v : Fin (0 + l) → TangentSpace I x),
          ((w 0 l one β : A (0 + l)) :
              ∀ x : M, TangentSpace I x [⋀^Fin (0 + l)]→L[ℝ] ℂ) x v =
            ((β : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] ℂ) x)
              (fun i => v (Fin.cast (Nat.zero_add l).symm i))) ∧
        (∀ (k : ℕ) (α : A k) (x : M) (v : Fin (k + 0) → TangentSpace I x),
          ((w k 0 α one : A (k + 0)) :
              ∀ x : M, TangentSpace I x [⋀^Fin (k + 0)]→L[ℝ] ℂ) x v =
            ((α : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x)
              (fun i => v (Fin.cast (Nat.add_zero k).symm i)))) ∧
      (∀ (k l : ℕ) (α : A k) (β : A l) (x : M) (v : Fin (l + k) → TangentSpace I x),
        ((w l k β α : A (l + k)) : ∀ x : M, TangentSpace I x [⋀^Fin (l + k)]→L[ℝ] ℂ) x v =
          ((-1 : ℂ) ^ (k * l)) *
            ((w k l α β : A (k + l)) :
              ∀ x : M, TangentSpace I x [⋀^Fin (k + l)]→L[ℝ] ℂ) x
              (fun i => v (Fin.cast (Nat.add_comm k l) i))) } := by
  intro A
  -- the Tau Ceti provider for the wedge of smooth forms, for the pairing by complex multiplication
  let μ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  -- the identification of `A k` with the Tau Ceti smooth `ℂ`-valued `k`-forms
  -- (the node `complex_valued_forms_is_smooth_form`)
  let sf : ∀ k : ℕ, A k → TauCeti.SmoothForm I M ℂ k := fun k α =>
    ⟨α.1,
      (TauCeti.IsSmoothForm.mem_smoothBundleForms
        ((HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm I M k α.1).mp α.2))⟩
  let fromSmooth : ∀ k : ℕ, TauCeti.SmoothForm I M ℂ k → A k := fun k φ =>
    ⟨φ.1, (HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm I M k φ.1).mpr (by
      rw [TauCeti.isSmoothForm_def]
      exact (TauCeti.isSmoothBundleForm_def ∞ φ.1).mp
        ((TauCeti.mem_smoothBundleForms (I := I) (F := ℂ)
          (V := Bundle.Trivial M ℂ)).mp φ.2))⟩
  -- on one fibre, the shuffle-sum wedge of the node `fibre_wedge` IS the Tau Ceti paired wedge:
  -- `HodgeAtoms.fibreWedge` is by definition `ContinuousAlternatingMap.wedgeMul`, which is the
  -- paired wedge for multiplication
  have hfwMul : ∀ (k l : ℕ) (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ),
      (HodgeAtoms.fibreWedge E).1 a b = ContinuousAlternatingMap.wedgeMul a b :=
    fun k l a b => rfl
  have hfw : ∀ (k l : ℕ) (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ),
      (HodgeAtoms.fibreWedge E).1 a b =
        ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ a b := by
    intro k l a b
    rw [hfwMul, ContinuousAlternatingMap.wedgeMul_def]
  -- the provider's wedge, read at a point: the smooth paired wedge evaluates through the
  -- pointwise paired wedge (`TauCeti.RoughForm.wedgeWith_apply'`)
  have hpw : ∀ (k l : ℕ) (α : A k) (β : A l) (x : M),
      ((TauCeti.SmoothForm.wedgeWith μ (sf k α) (sf l β) :
        TauCeti.SmoothForm I M ℂ (k + l)).1 x) =
        (HodgeAtoms.fibreWedge E).1 (α.1 x) (β.1 x) := by
    intro k l α β x
    rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.RoughForm.wedgeWith_apply']
    exact (hfw k l (α.1 x) (β.1 x)).symm
  -- the fibre wedge is complex-bilinear, from its shuffle-sum formula
  have hsmulL : ∀ {k l : ℕ} (c : ℂ) (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ),
      (HodgeAtoms.fibreWedge E).1 (c • a) b = c • (HodgeAtoms.fibreWedge E).1 a b := by
    intro k l c a b
    ext v
    simp only [(HodgeAtoms.fibreWedge E).2, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hsmulR : ∀ {k l : ℕ} (c : ℂ) (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ),
      (HodgeAtoms.fibreWedge E).1 a (c • b) = c • (HodgeAtoms.fibreWedge E).1 a b := by
    intro k l c a b
    ext v
    simp only [(HodgeAtoms.fibreWedge E).2, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  -- the product: transport to Tau Ceti smooth forms, wedge there, transport back
  let w : ∀ k l : ℕ, A k →ₗ[ℂ] A l →ₗ[ℂ] A (k + l) := fun k l =>
    LinearMap.mk₂ ℂ
      (fun α β => fromSmooth (k + l) (TauCeti.SmoothForm.wedgeWith μ (sf k α) (sf l β)))
      (fun α₁ α₂ β => by
        apply Subtype.ext
        funext x
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [hpw k l (α₁ + α₂) β x, hpw k l α₁ β x, hpw k l α₂ β x]
        simp only [Submodule.coe_add, Pi.add_apply]
        exact ContinuousAlternatingMap.wedgeMul_add_left (E := E) (A := ℂ) (α₁.1 x) (α₂.1 x) (β.1 x))
      (fun c α β => by
        apply Subtype.ext
        funext x
        simp only [Submodule.coe_smul, Pi.smul_apply]
        rw [hpw k l (c • α) β x, hpw k l α β x]
        simp only [Submodule.coe_smul, Pi.smul_apply]
        exact hsmulL c (α.1 x) (β.1 x))
      (fun α β₁ β₂ => by
        apply Subtype.ext
        funext x
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [hpw k l α (β₁ + β₂) x, hpw k l α β₁ x, hpw k l α β₂ x]
        simp only [Submodule.coe_add, Pi.add_apply]
        exact ContinuousAlternatingMap.wedgeMul_add_right (E := E) (A := ℂ) (α.1 x) (β₁.1 x) (β₂.1 x))
      (fun c α β => by
        apply Subtype.ext
        funext x
        simp only [Submodule.coe_smul, Pi.smul_apply]
        rw [hpw k l α (c • β) x, hpw k l α β x]
        simp only [Submodule.coe_smul, Pi.smul_apply]
        exact hsmulR c (α.1 x) (β.1 x))
  have hwpoint : ∀ (k l : ℕ) (α : A k) (β : A l) (x : M),
      ((w k l α β : A (k + l)) : ∀ x : M, TangentSpace I x [⋀^Fin (k + l)]→L[ℝ] ℂ) x =
        (HodgeAtoms.fibreWedge E).1 (α.1 x) (β.1 x) :=
    fun k l α β x => hpw k l α β x
  -- the defining property of the smooth forms `A k` of the node `complex_valued_forms`
  have hA : ∀ (k : ℕ) (η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ),
      η ∈ A k ↔ ∀ (e : Trivialization E (π E (TangentSpace I : M → Type u)))
          [MemTrivializationAtlas e],
        ContMDiffOn I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ) ∞
          (fun x => (η x).compContinuousLinearMap (e.symmL ℝ x)) e.baseSet :=
    (HodgeAtoms.complexValuedForms I M).2.1
  -- the constant function `1` is a smooth `0`-form
  let one0 : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ :=
    fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℂ)
  have hone : one0 ∈ A 0 := by
    rw [hA]
    intro e _
    have h : (fun x : M => (one0 x).compContinuousLinearMap (e.symmL ℝ x)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ) := by
      funext x
      ext v
      simp [one0]
    rw [h]
    exact contMDiffOn_const
  let one : A 0 := ⟨one0, hone⟩
  -- the algebra laws, read pointwise off the fibre lemmas
  refine ⟨w, hwpoint,
    fun k l m α β γ x v => by
      exact TauCeti.SmoothForm.wedgeWith_assoc_apply μ μ μ μ
        (fun a b c : ℂ => mul_assoc a b c) (sf k α) (sf l β) (sf m γ) x v,
    ⟨one, fun x => rfl,
      fun l β x v => by
        rw [hwpoint 0 l one β x]
        exact (HodgeAtoms.fibreWedge_unit E).1 l (β.1 x) v,
      fun k α x v => by
        rw [hwpoint k 0 α one x]
        exact (HodgeAtoms.fibreWedge_unit E).2 k (α.1 x) v⟩,
    fun k l α β x v => by
      change (TauCeti.SmoothForm.wedgeWith μ (sf l β) (sf k α)).1 x v =
        _ * (TauCeti.SmoothForm.wedgeWith μ (sf k α) (sf l β)).1 x _
      simpa only [Nat.mul_comm l k, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Function.comp_def] using
        TauCeti.SmoothForm.wedgeWith_comm μ (fun a b : ℂ => mul_comm a b) (sf l β) (sf k α) x v⟩

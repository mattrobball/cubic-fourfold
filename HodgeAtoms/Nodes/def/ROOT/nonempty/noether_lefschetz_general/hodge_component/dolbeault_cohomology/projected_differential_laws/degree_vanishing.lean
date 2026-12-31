module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_wedge_span
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Geometry.Manifold.StructureGroupoid
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

set_option quotPrecheck false in
/-- The degree-`p + q` eigenspace of the complex structure in algebraic alternating maps. -/
local notation "complexTypeEigenspace(" V ", " p ", " q ")" =>
  HodgeAtoms.complexTypeEigenspace V p q

public section

open scoped Manifold

universe u v

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.projected_differential_laws.degree_vanishing.pointwise_type_vanishing"]
theorem HodgeAtoms.pointwiseTypePieces_eq_bot_of_excess_degree
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (n p q : ℕ) (hn : Module.finrank ℂ V = n)
    (hdegree : p > n ∨ q > n) :
    complexTypeEigenspace(V, p, q) = ⊥ := by
  classical
  rw [HodgeAtoms.complexTypeEigenspace_eq_wedge_span]
  unfold wedgeSpan
  rw [Submodule.span_eq_bot]
  intro ω hω
  rcases hω with ⟨α, β, hα, hβ, rfl⟩
  have hα' (i : Fin p) : ∀ v, α i (Complex.I • v) = Complex.I * α i v := hα i
  have hβ' (i : Fin q) : ∀ v, β i (Complex.I • v) = -Complex.I * β i v := hβ i
  let complexCovector (f : V →ₗ[ℝ] ℂ)
      (hf : ∀ v, f (Complex.I • v) = Complex.I * f v) : V →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro z v
        rw [← z.re_add_im, add_smul, mul_smul]
        simp only [Complex.coe_smul, LinearMap.map_add, LinearMap.map_smul, hf]
        simp only [← Complex.coe_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  let antiComplexCovector (f : V →ₗ[ℝ] ℂ)
      (hf : ∀ v, f (Complex.I • v) = -Complex.I * f v) : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => star (f v)
      map_add' := by intro v w; simp
      map_smul' := by
        intro z v
        rw [← z.re_add_im, add_smul, mul_smul]
        simp only [Complex.coe_smul, LinearMap.map_add, LinearMap.map_smul, hf]
        simp only [← Complex.coe_smul, smul_eq_mul, RingHom.id_apply]
        change star ((z.re : ℂ) * f v + (z.im : ℂ) * (-Complex.I * f v)) =
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * star (f v)
        simp only [star_add, star_mul, star_neg, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        ring }
  let realify : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℝ] ℂ) :=
    { toFun := fun f => f.restrictScalars ℝ
      map_add' := by intro f g; ext v; rfl
      map_smul' := by intro c f; ext v; rfl }
  let forms : Fin (p + q) → V →ₗ[ℝ] ℂ := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl r => α r
    | Sum.inr s => β s
  have hforms_dep : ¬ LinearIndependent ℂ forms := by
    intro hforms
    rcases hdegree with hp | hq
    · let cov : Fin p → V →ₗ[ℂ] ℂ := fun i => complexCovector (α i) (hα' i)
      have hsmall := hforms.comp (Fin.castAdd q) (by
        intro i j hij
        exact Fin.ext (by simpa using congrArg Fin.val hij))
      have hsmall' : LinearIndependent ℂ (fun i : Fin p => realify (cov i)) := by
        convert hsmall using 1
        funext i
        ext v
        simp [forms, cov, realify, complexCovector, finSumFinEquiv_symm_apply_castAdd]
      have hdual : LinearIndependent ℂ cov := LinearIndependent.of_comp realify hsmall'
      have hle : p ≤ n := by
        have hle := hdual.fintype_card_le_finrank
        simpa [Subspace.dual_finrank_eq, hn] using hle
      exact (not_le_of_gt hp) hle
    · let cov : Fin q → V →ₗ[ℂ] ℂ := fun i => antiComplexCovector (β i) (hβ' i)
      have hsmall : LinearIndependent ℂ β := by
        convert hforms.comp (Fin.natAdd p) (by
          intro i j hij
          exact Fin.ext (by simpa using congrArg Fin.val hij)) using 1
        funext i
        simp [forms, finSumFinEquiv_symm_apply_natAdd]
      have hdual : LinearIndependent ℂ cov := by
        rw [Fintype.linearIndependent_iff]
        intro c hsum i
        have hpoint (v : V) : ∑ j, c j * star (β j v) = 0 := by
          have h := congrArg (fun f : V →ₗ[ℂ] ℂ => f v) hsum
          simpa [cov, antiComplexCovector] using h
        have hreal : ∑ j, star (c j) • β j = 0 := by
          ext v
          have h := congrArg star (hpoint v)
          simpa [map_sum, map_mul, star_star, smul_eq_mul, mul_comm] using h
        have hzero := (Fintype.linearIndependent_iff.mp hsmall)
          (fun j => star (c j)) hreal i
        simpa using congrArg star hzero
      have hle : q ≤ n := by
        have hle := hdual.fintype_card_le_finrank
        simpa [Subspace.dual_finrank_eq, hn] using hle
      exact (not_le_of_gt hq) hle
  change MultilinearMap.alternatization
      ((MultilinearMap.mkPiAlgebra ℝ (Fin (p + q)) ℂ).compLinearMap forms) = 0
  ext x
  let M : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := fun i j => forms j (x i)
  have hdet :
      MultilinearMap.alternatization
        ((MultilinearMap.mkPiAlgebra ℝ (Fin (p + q)) ℂ).compLinearMap forms) x = M.det := by
    rw [Matrix.det_apply]
    simp only [MultilinearMap.alternatization_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      MultilinearMap.domDomCongr_apply, M]
  let eval : (V →ₗ[ℝ] ℂ) →ₗ[ℂ] (Fin (p + q) → ℂ) :=
    { toFun := fun f j => f (x j)
      map_add' := by intro f g; funext j; rfl
      map_smul' := by intro c f; funext j; rfl }
  have hcols :
      ¬ LinearIndependent ℂ (fun i : Fin (p + q) => (Matrix.transpose M) i) := by
    intro hcols
    have hforms : LinearIndependent ℂ forms := by
      apply LinearIndependent.of_comp eval
      convert hcols using 1
      funext i j
      rfl
    exact hforms_dep hforms
  have hdetzero : M.det = 0 := by
    exact Matrix.det_eq_zero_of_not_linearIndependent_cols hcols
  rw [hdet, hdetzero]
  simp



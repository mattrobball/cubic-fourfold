module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A unitary eigenframe.** For an orthogonal complex structure `J` on a real inner product
space of dimension `2 n` and a symmetric operator `S` commuting with `J`, there are vectors
`e₁, …, eₙ` with `e₁, …, eₙ, J e₁, …, J eₙ` orthonormal and each `eⱼ` an eigenvector of `S`. -/
theorem exists_unitary_eigenframe (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n)
    (S : V →ₗ[ℝ] V) (hS : ∀ u w, ⟪S u, w⟫ = ⟪u, S w⟫) (hSJ : ∀ u, S (J u) = J (S u)) :
    ∃ (e : Fin n → V) (lam : Fin n → ℝ), Orthonormal ℝ (Sum.elim e (fun j => J (e j))) ∧
      ∀ j, S (e j) = lam j • e j := by
  classical
  have hJn : ∀ v, ‖J v‖ = ‖v‖ := J.norm_apply hJ
  let := J.complexInnerProductSpace hJn
  let := J.complexInnerProductSpace_isScalarTower hJn
  have hsmul (z : ℂ) (v : V) : z • v = z.re • v + z.im • J v :=
    J.complexInnerProductSpace_smul_def hJn z v
  have hinner (v w : V) : inner ℂ v w = (⟪v, w⟫ : ℂ) + Complex.I * (⟪J v, w⟫ : ℂ) :=
    J.complexInnerProductSpace_inner hJn v w
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hnC : Module.finrank ℂ V = n := by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, hn] at h
    omega
  let SC : V →ₗ[ℂ] V :=
    { toFun := S
      map_add' := S.map_add
      map_smul' := fun z v => by
        simp only [RingHom.id_apply]
        rw [hsmul, hsmul, map_add, S.map_smul, S.map_smul, hSJ] }
  have hSC : SC.IsSymmetric := by
    intro x y
    simp only [SC, LinearMap.coe_mk, AddHom.coe_mk, hinner, ← hSJ]
    rw [hS, hS (J x)]
  let E := hSC.eigenvectorBasis hnC
  refine ⟨fun j => E j, hSC.eigenvalues hnC, ?_, fun j => ?_⟩
  · have hE := orthonormal_iff_ite.1 E.orthonormal
    have hre (i j : Fin n) : ⟪E i, E j⟫ = if i = j then 1 else 0 := by
      have := congrArg Complex.re (hE i j)
      rw [hinner] at this
      simpa [apply_ite] using this
    have him (i j : Fin n) : ⟪J (E i), E j⟫ = 0 := by
      have := congrArg Complex.im (hE i j)
      rw [hinner] at this
      simpa [apply_ite] using this
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simpa using hre i j
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
      rw [← neg_eq_zero, ← AlmostComplexStructure.inner_apply_left hJ, him]
    · simpa using him i j
    · simpa [hJ] using hre i j
  · have h := hSC.apply_eigenvectorBasis hnC j
    change S (E j) = _ at h
    rw [h, hsmul]
    simp
    rfl

/-- **Unitary diagonalization of a real `(1,1)`-form.** For an orthogonal complex structure `J` on a
finite-dimensional real inner product space of dimension `2 n`, every real two-form `a` with
`a (J u, J w) = a (u, w)` is diagonal in some unitary frame. The associated symmetric operator
`S`, defined by `⟪S u, w⟫ = a (u, J w)`, commutes with `J`; applying the finite-dimensional
Hermitian spectral theorem gives vectors `e₁, …, eₙ` such that `e₁, …, eₙ, J e₁, …, J eₙ` are
orthonormal eigenvectors in pairs, and real numbers `λⱼ` with `a = ∑ⱼ λⱼ eⱼ* ∧ (J eⱼ)*`. -/
@[blueprint "real_11_unitary_diagonalization"]
theorem real11_unitaryDiagonalization (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n)
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (ha : ∀ u w, a ![J u, J w] = a ![u, w]) :
    ∃ (e : Fin n → V) (lam : Fin n → ℝ), Orthonormal ℝ (Sum.elim e (fun j => J (e j))) ∧
      ∀ u w, a ![u, w] =
        ∑ j, lam j * (⟪e j, u⟫ * ⟪J (e j), w⟫ - ⟪e j, w⟫ * ⟪J (e j), u⟫) := by
  classical
  have hskew : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫ := AlmostComplexStructure.inner_apply_left hJ
  -- `a` is linear in each slot
  let A := a.toContinuousMultilinearMap.toMultilinearMap
  have hl1 (x u : V) : A.toLinearMap ![0, x] 0 u = a ![u, x] := by
    rw [MultilinearMap.toLinearMap_apply]
    refine congrArg a (funext fun i => ?_)
    fin_cases i <;> rfl
  have hl2 (u x : V) : A.toLinearMap ![u, 0] 1 x = a ![u, x] := by
    rw [MultilinearMap.toLinearMap_apply]
    refine congrArg a (funext fun i => ?_)
    fin_cases i <;> rfl
  have hneg2 (u x : V) : a ![u, -x] = -a ![u, x] := by
    rw [← hl2, map_neg, hl2]
  let b := stdOrthonormalBasis ℝ V
  let S : V →ₗ[ℝ] V := ∑ i, (A.toLinearMap ![0, J (b i)] 0).smulRight (b i)
  have hS (u w : V) : ⟪S u, w⟫ = a ![u, J w] := by
    have hw : J w = ∑ i, ⟪b i, w⟫ • J (b i) := by
      conv_lhs => rw [← b.sum_repr' w]
      simp [_root_.map_sum]
    rw [hw, ← hl2, _root_.map_sum]
    simp only [hl2]
    simp only [S, LinearMap.sum_apply, LinearMap.smulRight_apply, sum_inner,
      real_inner_smul_left, hl1]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← hl2 u (⟪b i, w⟫ • J (b i)), LinearMap.map_smul, smul_eq_mul, mul_comm, hl2]
  have hSsym (u w : V) : ⟪S u, w⟫ = ⟪u, S w⟫ := by
    rw [real_inner_comm (S w) u, hS, hS, ← ha w, J.apply_apply, hneg2, ContinuousAlternatingMap.apply_vecCons_swap]
  have hSJ (u : V) : S (J u) = J (S u) := by
    refine ext_inner_right ℝ fun w => ?_
    rw [hS, hskew, hS, ha, J.apply_apply, hneg2, neg_neg]
  obtain ⟨e, lam, he, hSe⟩ := exists_unitary_eigenframe J hJ hn S hSsym hSJ
  refine ⟨e, lam, he, fun u w => ?_⟩
  let B : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V := OrthonormalBasis.mk he (by
    rw [he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn]; ring)])
  have hB : ∀ i, B i = Sum.elim e (fun j => J (e j)) i := fun i => by simp [B]
  have hw2 : a ![u, w] = -⟪S u, J w⟫ := by rw [hS, J.apply_apply, hneg2, neg_neg]
  have hu : S u = ∑ j, ((⟪e j, u⟫ * lam j) • e j + (⟪J (e j), u⟫ * lam j) • J (e j)) := by
    conv_lhs => rw [← B.sum_repr' u]
    rw [_root_.map_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB, hB, Sum.elim_inl, Sum.elim_inr, LinearMap.map_smul, LinearMap.map_smul, hSJ, hSe,
      AlmostComplexStructure.apply_smul, smul_smul, smul_smul]
  rw [hw2, hu, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hej : ⟪e j, J w⟫ = -⟪J (e j), w⟫ := by rw [hskew, neg_neg]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hej, hJ]
  ring

end HodgeAtoms

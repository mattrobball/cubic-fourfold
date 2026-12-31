module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

public section

namespace HodgeAtoms

/-- A product of polynomials which are each homogeneous in one degree is homogeneous in the sum
of the degrees. -/
private theorem coeff_prod_homogeneous {J : Type*} (s : Finset J) (f : J → Polynomial ℂ)
    (k : J → ℤ) (hf : ∀ i ∈ s, ∀ r : ℕ, (f i).coeff r ≠ 0 → 2 * (r : ℤ) = k i) :
    ∀ r : ℕ, (∏ i ∈ s, f i).coeff r ≠ 0 → 2 * (r : ℤ) = ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r hr
    rw [Finset.prod_empty, Polynomial.coeff_one] at hr
    have : r = 0 := by by_contra h; exact hr (if_neg h)
    simp [this]
  | insert a s ha ih =>
    intro r hr
    rw [Finset.prod_insert ha, Polynomial.coeff_mul] at hr
    obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have h1 := hf a (Finset.mem_insert_self a s) u (left_ne_zero_of_mul hne)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) v (right_ne_zero_of_mul hne)
    have h3 : u + v = r := by simpa using huv
    rw [Finset.sum_insert ha, ← h1, ← h2, ← h3]
    push_cast
    ring

/-- A pairing of a free module over the polynomial ring with homogeneous values is perfect if
its constant term only degenerates on the multiples of the variable. -/
theorem polynomialPairing_bijective_of_constantTerm {H : Type*} [AddCommGroup H]
    [Module (Polynomial ℂ) H] {N : ℕ} (b : Module.Basis (Fin N) (Polynomial ℂ) H)
    (P : H →ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) (d : Fin N → ℕ) (m : ℕ)
    (hdeg : ∀ i j (r : ℕ), (P (b i) (b j)).coeff r ≠ 0 →
      2 * (r : ℤ) = (d i : ℤ) + d j - 2 * m)
    (hres : ∀ h : H, (∀ y, (P h y).coeff 0 = 0) → ∃ h', h = (Polynomial.X : Polynomial ℂ) • h') :
    Function.Bijective P := by
  classical
  let M := LinearMap.toMatrix b b.dualBasis P
  have hM (i j) : M i j = P (b j) (b i) := 
    (LinearMap.toMatrix_apply b b.dualBasis P i j).trans (b.dualBasis_repr _ _)
  have h0 : M.det.coeff 0 ≠ 0 := by
    intro h
    have h' : (M.map (Polynomial.constantCoeff (R := ℂ))).det = 0 := by
      have := RingHom.map_det (Polynomial.constantCoeff (R := ℂ)) M
      rw [RingHom.mapMatrix_apply] at this
      rw [← this]
      exact h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h'
    let h : H := ∑ j, Polynomial.C (v j) • b j
    have hb (i) : (P h (b i)).coeff 0 = 0 := by
      have := congrFun hv0 i
      rw [Matrix.mulVec, dotProduct] at this
      simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [Matrix.map_apply, hM, mul_comm]
      rfl
    obtain ⟨h', hh⟩ := hres h fun y => by
      rw [← b.sum_repr y, map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul, Polynomial.mul_coeff_zero, hb, mul_zero]
    apply hv
    funext j
    have e := congrArg (fun z => (b.repr z j).coeff 0) hh
    simpa [h, Finsupp.single_apply] using e
  have hdet : ∀ r : ℕ, M.det.coeff r ≠ 0 →
      2 * (r : ℤ) = 2 * (∑ i, (d i : ℤ)) - 2 * m * N := by
    intro r hr
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff] at hr
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have hσ' : (∏ i, M (σ i) i).coeff r ≠ 0 := by
      intro hz
      apply hσ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, hz]
    have := coeff_prod_homogeneous Finset.univ (fun i => M (σ i) i)
      (fun i => (d i : ℤ) + d (σ i) - 2 * m) (fun i _ r hr => by
        rw [hM] at hr
        exact hdeg _ _ r hr) r hσ'
    rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i => (d i : ℤ))]
    simp
    ring
  have hC : M.det = Polynomial.C (M.det.coeff 0) := by
    ext r
    rw [Polynomial.coeff_C]
    split_ifs with hr
    · rw [hr]
    · by_contra hne
      have h1 := hdet r hne
      have h2 := hdet 0 h0
      apply hr
      omega
  have hu : IsUnit M.det := by
    rw [hC]
    exact (Ne.isUnit h0).map Polynomial.C
  have he := (LinearEquiv.ofIsUnitDet hu).bijective
  have hf : ⇑(LinearEquiv.ofIsUnitDet hu) = ⇑P := funext fun x => LinearEquiv.ofIsUnitDet_apply hu x
  rwa [hf] at he

end HodgeAtoms


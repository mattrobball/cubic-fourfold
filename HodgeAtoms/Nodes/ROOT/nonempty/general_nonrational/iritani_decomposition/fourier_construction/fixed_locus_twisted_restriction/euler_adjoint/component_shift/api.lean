module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ


/-- Shifting the polynomial test by `X ^ n` shifts the Laurent coefficient
index of the component pairing by `-n`. -/
theorem bigJFixed_componentScalar_mul_X_pow_coeff (M : TopCat.{0})
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type)))
    (p : Polynomial (OrdinaryCohomologyRing M ℂ)) (n : ℕ) (k : ℤ) :
    (bigJFixed_componentScalar M z (p * Polynomial.X ^ n)).coeff k =
      (bigJFixed_componentScalar M z p).coeff (k - n) := by
  have hT : ∀ (kk : ℤ) (t : Laur) (l : ℕ), (LaurentPolynomial.T (l : ℤ) * t).coeff kk =
      t.coeff (kk - l) := by
    intro kk t l
    rw [mul_comm, LaurentPolynomial.coeff_mul_T]
  have hcoeffsum : ∀ (s : Finset ℕ) (f : ℕ → Laur) (kk : ℤ),
      (∑ i ∈ s, f i).coeff kk = ∑ i ∈ s, (f i).coeff kk := by
    intro s f kk
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  unfold bigJFixed_componentScalar
  simp only [hcoeffsum, hT]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsub : Finset.image (· + n) p.support ⊆ (p * Polynomial.X ^ n).support := by
    intro l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    rw [Polynomial.mem_support_iff, Polynomial.coeff_mul_X_pow]
    exact Polynomial.mem_support_iff.mp ha
  have hf : ∀ l ∈ (p * Polynomial.X ^ n).support,
      l ∉ Finset.image (· + n) p.support →
      (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v (((p * Polynomial.X ^ n).coeff l) v)))) (z v)).coeff
          (k - (l : ℤ)) = 0 := by
    intro l _ hlmem
    have hcoeff : (p * Polynomial.X ^ n).coeff l = 0 := by
      by_cases hnl : n ≤ l
      · have h1 : (p * Polynomial.X ^ n).coeff l = p.coeff (l - n) := by
          rw [← Polynomial.coeff_mul_X_pow p n (l - n), Nat.sub_add_cancel hnl]
        rw [h1]
        exact Polynomial.notMem_support_iff.mp (fun hmem =>
          hlmem (Finset.mem_image.mpr ⟨l - n, hmem, by omega⟩))
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have h2 : ij.2 ≠ n := by omega
        simp [Polynomial.coeff_X_pow, h2]
    rw [hcoeff]
    simp only [DFinsupp.zero_apply, map_zero, LinearMap.comp_zero]
    induction (z v) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
    | tmul a b => simp [TensorProduct.lift.tmul]
  rw [← Finset.sum_subset hsub hf, Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.coeff_mul_X_pow]
  have hidx : k - ((l + n : ℕ) : ℤ) = (k - (n : ℤ)) - (l : ℤ) := by push_cast; ring
  rw [hidx]

/-- Scaling the polynomial test by a complex scalar scales the component
pairing by that scalar. -/
theorem bigJFixed_componentScalar_smul_coeff (M : TopCat.{0})
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type)))
    (p : Polynomial (OrdinaryCohomologyRing M ℂ)) (c : ℂ) (k : ℤ) :
    (bigJFixed_componentScalar M z (c • p)).coeff k =
      c • (bigJFixed_componentScalar M z p).coeff k := by
  by_cases hc : c = 0
  · subst hc
    simp [bigJFixed_componentScalar]
  have hT : ∀ (t : Laur) (l : ℕ), (LaurentPolynomial.T (l : ℤ) * t).coeff k =
      t.coeff (k - l) := by
    intro t l
    rw [mul_comm, LaurentPolynomial.coeff_mul_T]
  have hpt (v : ℕ) (y : OrdinaryCohomologyRing M ℂ)
      (t : Laur ⊗[ℚ] (Homology ℚ M v : Type)) :
      TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v ((c • y) v)))) t =
        algebraMap ℂ Laur c * TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v (y v)))) t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
    | tmul a x =>
      rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
      have hcomp : ((c • y) v) = c • (y v) := DFinsupp.smul_apply c y v
      rw [hcomp, map_smul]
      show a * (algebraMap ℂ Laur (c • mixedKroneckerPairing ℂ M v (y v) x)) =
        algebraMap ℂ Laur c * (a * algebraMap ℂ Laur (mixedKroneckerPairing ℂ M v (y v) x))
      rw [smul_eq_mul, map_mul]
      ring
  have hsupp : (c • p).support = p.support := by
    ext l
    simp [Polynomial.mem_support_iff, Polynomial.coeff_smul, smul_eq_zero, hc]
  have hcoeffsum : ∀ (s : Finset ℕ) (f : ℕ → Laur) (kk : ℤ),
      (∑ i ∈ s, f i).coeff kk = ∑ i ∈ s, (f i).coeff kk := by
    intro s f kk
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  unfold bigJFixed_componentScalar
  simp only [hcoeffsum, hT,
    Polynomial.coeff_smul, hsupp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hpt v (p.coeff l) (z v), ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul_apply]

/-- The component pairing is additive in the polynomial test over a finite
sum. -/
theorem bigJFixed_componentScalar_sum_polynomial_coeff (M : TopCat.{0})
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type)))
    {ι : Type*} (s : Finset ι) (f : ι → Polynomial (OrdinaryCohomologyRing M ℂ)) (k : ℤ) :
    (bigJFixed_componentScalar M z (∑ i ∈ s, f i)).coeff k =
      ∑ i ∈ s, (bigJFixed_componentScalar M z (f i)).coeff k := by
  classical
  have hcoeffsumℕ : ∀ (s : Finset ℕ) (g : ℕ → Laur) (kk : ℤ),
      (∑ i ∈ s, g i).coeff kk = ∑ i ∈ s, (g i).coeff kk := by
    intro s g kk
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hcoeffsumι : ∀ (g : ι → Laur) (kk : ℤ),
      (∑ i ∈ s, g i).coeff kk = ∑ i ∈ s, (g i).coeff kk := by
    intro g kk
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hT : ∀ (kk : ℤ) (t : Laur) (l : ℕ), (LaurentPolynomial.T (l : ℤ) * t).coeff kk =
      t.coeff (kk - l) := by
    intro kk t l
    rw [mul_comm, LaurentPolynomial.coeff_mul_T]
  have hpolycoeff : ∀ (l : ℕ), (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
    intro l
    clear hcoeffsumι hcoeffsumℕ
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hzero : ∀ (v : ℕ) (y : OrdinaryCohomologyRing M ℂ), y = 0 → ∀ (kk : ℤ),
      (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v (y v)))) (z v)).coeff kk = 0 := by
    intro v y hy kk
    rw [hy]
    simp only [DFinsupp.zero_apply, map_zero, LinearMap.comp_zero]
    induction (z v) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
    | tmul a b => simp [TensorProduct.lift.tmul]
  have hsumterm : ∀ (v l : ℕ) (t : Laur ⊗[ℚ] (Homology ℚ M v : Type)) (kk : ℤ),
      (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v (((∑ i ∈ s, f i).coeff l) v)))) t).coeff kk =
        ∑ i ∈ s, (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v (((f i).coeff l) v)))) t).coeff kk := by
    intro v l t kk
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
        Finset.sum_add_distrib]
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply]
      have hcomp : (((∑ i ∈ s, f i).coeff l) v) = ∑ i ∈ s, ((f i).coeff l) v := by
        rw [hpolycoeff l]
        exact DFinsupp.finsetSum_apply s (fun i => (f i).coeff l) v
      rw [hcomp]
      simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, LinearMap.compl₂_apply,
        LinearMap.comp_apply, map_sum, Finset.mul_sum, hcoeffsumι]
  have hsupp : (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i => (f i).support) := by
    intro l hl
    rw [Polynomial.mem_support_iff, hpolycoeff l] at hl
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    exact Finset.mem_biUnion.mpr ⟨i, hi, Polynomial.mem_support_iff.mpr hne⟩
  unfold bigJFixed_componentScalar
  simp only [hcoeffsumℕ, hT]
  rw [Finset.sum_comm (s := s) (t := DFinsupp.support z)]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc (∑ l ∈ (∑ i ∈ s, f i).support,
        (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
            (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
              (mixedKroneckerPairing ℂ M v (((∑ i ∈ s, f i).coeff l) v)))) (z v)).coeff
            (k - (l : ℤ)))
      = ∑ l ∈ s.biUnion (fun i => (f i).support),
          (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
              (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
                (mixedKroneckerPairing ℂ M v (((∑ i ∈ s, f i).coeff l) v)))) (z v)).coeff
              (k - (l : ℤ)) := by
        refine Finset.sum_subset hsupp fun l _ hl => ?_
        have hcoeff0 : (∑ i ∈ s, f i).coeff l = 0 :=
          Polynomial.notMem_support_iff.mp hl
        exact hzero v _ hcoeff0 _
    _ = ∑ l ∈ s.biUnion (fun i => (f i).support),
          ∑ i ∈ s, (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
              (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
                (mixedKroneckerPairing ℂ M v (((f i).coeff l) v)))) (z v)).coeff
              (k - (l : ℤ)) := by
        refine Finset.sum_congr rfl fun l _ => hsumterm v l (z v) (k - (l : ℤ))
    _ = ∑ i ∈ s, ∑ l ∈ s.biUnion (fun i => (f i).support),
          (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
              (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
                (mixedKroneckerPairing ℂ M v (((f i).coeff l) v)))) (z v)).coeff
              (k - (l : ℤ)) := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ l ∈ (f i).support,
          (TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂
              (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
                (mixedKroneckerPairing ℂ M v (((f i).coeff l) v)))) (z v)).coeff
              (k - (l : ℤ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (f i).support) hi)
          fun l _ hl => ?_).symm
        exact hzero v _ (Polynomial.notMem_support_iff.mp hl) _

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.TensorProduct.IsDomain

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Multiplication by the canonical scalar z shifts the native z-coefficients. -/
@[blueprint "cone_bulk_z_coefficient_shift"]
theorem coneBulkZCoefficient_mul_z
    (R : Type) [CommRing R] (r : ℤ)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R (blowupLaurent R r).1
      (blowupLaurent R r).2.2.2.1 M degM wt d) :
    let laur := blowupLaurent R r
    let A := coneBulkCompletedAlgebra data
    let z : A := degreewiseCompletionCanonicalMap data.quotData
      ((laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X) ⊗ₜ[R] 1) ⊗ₜ[R] 1)
    let coeff (x : A) (q : M) (mb : _) (j : ℕ) (t : ℤ) :=
      laur.2.2.2.2.1.2.2 j t (coneBulkCoefficient data q mb x)
    ∀ (x : A) q mb j t,
      coeff (x * z) q mb j t = if 0 < j then coeff x q mb (j - 1) t else 0 := by
  intro laur A z coeff x q mb j t
  classical
  let p := laur.presentation
  let Z := LaurentPolynomial.C (Polynomial.X : Polynomial R)
  have hpoly (f : LaurentPolynomial (Polynomial R)) (k : ℤ) :
      (f * Z).coeff k = f.coeff k * Polynomial.X := by
    rw [mul_comm f Z, LaurentPolynomial.coeff_C_mul, mul_comm]
  have hzDegree : ∀ k j, (Z.coeff k).coeff j ≠ 0 →
      (j : ℤ) * 2 + k * (if Even r then -2 else -1) = 2 := by
    intro k j h
    by_cases hk : k = 0
    · subst k
      have hj : j = 1 := by
        by_contra hj
        simp [Z, Polynomial.coeff_X, Ne.symm hj] at h
      simp [hj]
    · simp [Z, hk] at h
  have hzMem : p.polynomialMap Z ∈ laur.grading 2 := by
    rw [p.polynomialMap_eq 2 ⟨Z, hzDegree⟩]
    exact Subtype.property _
  have hscalar (s : laur.carrier) :
      p.coefficient j t (s * p.polynomialMap Z) =
        if 0 < j then p.coefficient (j - 1) t s else 0 := by
    let degA : ℤ := if Even r then -2 else -1
    let n := t.toNat + 1
    have read (k : ℕ) (u : ℤ) (v : laur.grading u) (a : _)
        (ha : ((p.degreeEquiv u).symm v).val n =
          TauCeti.ModuleTower.quotientsπ _ _ n a) :
        p.coefficient k t (v : laur.carrier) =
          if u = (k : ℤ) * 2 + t * degA then
            ((a : LaurentPolynomial (Polynomial R)).coeff t).coeff k else 0 := by
      by_cases hu : u = (k : ℤ) * 2 + t * degA
      · rw [ite_eq_left hu]
        subst u
        simpa only [LinearEquiv.apply_symm_apply] using
          p.coefficient_eq k t ((p.degreeEquiv _).symm v) a ha
      · rw [ite_eq_right hu]
        simpa only [LinearEquiv.apply_symm_apply] using
          p.coefficient_eq_zero k t u ((p.degreeEquiv u).symm v) hu
    let : DirectSum.Decomposition laur.grading := p.isInternal.chooseDecomposition
    refine DirectSum.Decomposition.inductionOn (ℳ := laur.grading) ?_ ?_ ?_ s
    · simp
    · intro u v
      let cx := (p.degreeEquiv u).symm v
      obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ n (cx.val n)
      let m := (a : LaurentPolynomial (Polynomial R)).coeff.support.sup fun k => (-k).toNat
      have haLow (k : ℤ) (hk : k < -(m : ℤ)) :
          (a : LaurentPolynomial (Polynomial R)).coeff k = 0 := by
        by_contra h
        have hkMem : k ∈ (a : LaurentPolynomial (Polynomial R)).coeff.support :=
          Finsupp.mem_support_iff.mpr h
        have hkLe : (-k).toNat ≤ m := Finset.le_sup (f := fun k : ℤ => (-k).toNat) hkMem
        omega
      have hzLow (k : ℤ) (hk : k < -(0 : ℤ)) : Z.coeff k = 0 := by
        simp [Z, show k ≠ 0 by omega]
      have hab (k : ℤ) (i : ℕ)
          (hi : (((a : LaurentPolynomial (Polynomial R)) * Z).coeff k).coeff i ≠ 0) :
          (i : ℤ) * 2 + k * degA = u + 2 := by
        rw [hpoly] at hi
        cases i with
        | zero => exact (hi (Polynomial.coeff_mul_X_zero _)).elim
        | succ i =>
          rw [Polynomial.coeff_mul_X] at hi
          have h := a.2 k i hi
          change (i : ℤ) * 2 + k * degA = u at h
          omega
      let b : laur.grading (u + 2) :=
        ⟨(v : laur.carrier) * p.polynomialMap Z, p.mul_mem u 2 v ⟨_, hzMem⟩⟩
      let cz := (p.degreeEquiv 2).symm ⟨p.polynomialMap Z, hzMem⟩
      have hcan : (p.degreeEquiv 2 cz : laur.carrier) = p.polynomialMap Z := by
        simp only [cz, LinearEquiv.apply_symm_apply]
      have hcz : cz = TauCeti.ModuleTower.toLimQuotients _ _ ⟨Z, hzDegree⟩ := by
        apply (p.degreeEquiv 2).injective
        apply Subtype.ext
        exact hcan.trans (p.polynomialMap_eq 2 ⟨Z, hzDegree⟩)
      have hb : ((p.degreeEquiv (u + 2)).symm b).val n =
          TauCeti.ModuleTower.quotientsπ _ _ n ⟨(a : LaurentPolynomial (Polynomial R)) * Z, hab⟩ := by
        have hmem := p.mul_mem u 2 (p.degreeEquiv u cx) (p.degreeEquiv 2 cz)
        have hzRep : cz.val (n + m) = TauCeti.ModuleTower.quotientsπ _ _ (n + m) ⟨Z, hzDegree⟩ := by
          rw [hcz]
          exact TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _
        have ht := p.product_truncation u 2 cx cz n m 0 a ⟨Z, hzDegree⟩ hab hmem
          haLow hzLow ha.symm hzRep
        have heq : (⟨(p.degreeEquiv u cx : laur.carrier) * (p.degreeEquiv 2 cz : laur.carrier),
            hmem⟩ : laur.grading (u + 2)) = b := by
          apply Subtype.ext
          change (p.degreeEquiv u cx : laur.carrier) * (p.degreeEquiv 2 cz : laur.carrier) =
            (v : laur.carrier) * p.polynomialMap Z
          rw [hcan]
          simp only [cx, LinearEquiv.apply_symm_apply]
        rw [heq] at ht
        exact ht
      change p.coefficient j t (b : laur.carrier) = _
      rw [read j (u + 2) b _ hb, hpoly]
      cases j with
      | zero => simp only [Polynomial.coeff_mul_X_zero, ite_self, Nat.lt_irrefl, ite_false]
      | succ j =>
        rw [Polynomial.coeff_mul_X]
        simp only [Nat.zero_lt_succ, ite_true, Nat.succ_sub_one]
        rw [read j u v a ha.symm]
        have hd : u + 2 = (↑(j + 1) : ℤ) * 2 + t * degA ↔
            u = (j : ℤ) * 2 + t * degA := by omega
        simp only [hd]
    · intro a b ha hb
      rw [add_mul, map_add, ha, hb]
      by_cases hj : 0 < j
      · simp only [ite_eq_left hj, map_add]
      · simp only [ite_eq_right hj, add_zero]

  have hmul :
      coneBulkCoefficient data q mb (x * z) =
        coneBulkCoefficient data q mb x * p.polynomialMap Z := by
    have h := coneBulkCoefficient_mul_scalar data q mb 2 ⟨p.polynomialMap Z, hzMem⟩ x
    with_reducible exact h
  change p.coefficient j t (coneBulkCoefficient data q mb (x * z)) = _
  rw [hmul, hscalar]

end HodgeAtoms

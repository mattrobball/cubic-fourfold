module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- The raw substitution followed by Laurent inclusion preserves grades and coefficients.
If the curve projection preserves weights, the same map preserves each filtration level. -/
theorem coneToLaurentPolynomialControlMap_laws
    (R : Type) [CommRing R]
    (degZ : ℤ) (degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c) :
    let F := (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map laur.polynomialMap (AlgHom.id R (AddMonoidAlgebra R M_tgt)))
      (AlgHom.id R BulkPoly[R, d])).comp (coneToLaurentPolyMap R π ν BulkPoly[R, d])
    (∀ (w : ℤ) (a : src.grading w), F a.1 ∈ tgt.grading w) ∧
      (∀ (w : ℤ) (a : src.grading w) (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) =
          ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
            (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff k).coeff j) ∧
      ((∀ c, wtSrc c = wtTgt (π c)) →
        ∀ (n : ℕ) (x : ConePoly[R, Polynomial R, M_src, d]), x ∈ src.J n → F x ∈ tgt.J n) := by
  let L := LaurentPolynomial (Polynomial R)
  let Fraw := coneToLaurentPolyMap R π ν BulkPoly[R, d]
  let E : ConePoly[R, L, M_tgt, d] →ₐ[R] ConePoly[R, S, M_tgt, d] :=
    Algebra.TensorProduct.map
      (Algebra.TensorProduct.map laur.polynomialMap (AlgHom.id R _)) (AlgHom.id R _)
  have hsingle (p : Polynomial R) (c : M_src) (b : BulkPoly[R, d]) :
      E (Fraw ((p ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] b)) =
        (laur.polynomialMap (LaurentPolynomial.C p * LaurentPolynomial.T (ν c)) ⊗ₜ[R]
          AddMonoidAlgebra.single (π c) (1 : R)) ⊗ₜ[R] b := by
    dsimp only [Fraw]
    rw [coneToLaurentPolyMap_tmul_single]
    simp only [E, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hscalarGrade (u : ℤ) (p : Polynomial R) (hp : p ∈ GPoly u) (n : ℤ) :
      laur.polynomialMap (LaurentPolynomial.C p * LaurentPolynomial.T n) ∈
        GS (u + n * degA) := by
    have h : ∀ (k : ℤ) (j : ℕ),
        ((LaurentPolynomial.C p * LaurentPolynomial.T n).coeff k).coeff j ≠ 0 →
          (j : ℤ) * degZ + k * degA = u + n * degA := by
      intro k j hn
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hn
      split_ifs at hn with hk
      · subst k
        rw [(hGPoly u p).mp hp j hn]
      · exact (hn (Polynomial.coeff_zero j)).elim
    rw [laur.polynomialMap_eq _ ⟨_, h⟩]
    exact Subtype.property _
  have hgraded : ∀ (w : ℤ) (a : src.grading w), E (Fraw a.1) ∈ tgt.grading w := by
    obtain ⟨hP, hsrc⟩ := src.grading_eq
    obtain ⟨hS, htgt⟩ := tgt.grading_eq
    let GSrc : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GPoly, hP⟩
    let GTgt : TauCeti.InternalGrading R S ℤ := ⟨GS, hS⟩
    let GCurveSrc : TauCeti.InternalGrading R (AddMonoidAlgebra R M_src) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degSrc, AddMonoidAlgebra.gradeBy.isInternal degSrc⟩
    let GCurveTgt : TauCeti.InternalGrading R (AddMonoidAlgebra R M_tgt) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degTgt, AddMonoidAlgebra.gradeBy.isInternal degTgt⟩
    let GB : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
      ⟨fun z => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (z, p),
        (superPolyBulkFiltration R d).2.1⟩
    let GSrcInner := GSrc.tensorProduct GCurveSrc
    let GTgtInner := GTgt.tensorProduct GCurveTgt
    intro w a
    have ha : a.1 ∈ (GSrcInner.tensorProduct GB).piece w := by
      simpa only [hsrc] using a.2
    rw [htgt]
    let C := ((GTgtInner.tensorProduct GB).piece w).comap (E.comp Fraw).toLinearMap
    change a.1 ∈ C
    refine GSrcInner.tensorProduct_piece_le_of_add_eq GB (C := C) ?_ ha
    intro v z hvz pm hpm b hb
    let Cb := C.comap ((TensorProduct.mk R _ _).flip b)
    change pm ∈ Cb
    refine GSrc.tensorProduct_piece_le_of_add_eq GCurveSrc (C := Cb) ?_ hpm
    intro u v' huv p hp m hm
    let D := Cb.comap (TensorProduct.mk R _ _ p)
    change m ∈ D
    refine (Submodule.span_le.mpr ?_) (AddMonoidAlgebra.mem_span_support_coeff m)
    rintro _ ⟨c, hc, rfl⟩
    have hcdeg : degSrc c = v' := hm c hc
    change E (Fraw ((p ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] b)) ∈
      (GTgtInner.tensorProduct GB).piece w
    rw [hsingle]
    have htotal : (u + ν c * degA + degTgt (π c)) + z = w := by
      have hc := hdeg c
      omega
    rw [← htotal]
    exact GTgtInner.tmul_mem_tensorProduct GB
      (GTgt.tmul_mem_tensorProduct GCurveTgt (hscalarGrade u p hp (ν c))
        (AddMonoidAlgebra.single_mem_gradeBy degTgt (π c) (1 : R))) hb
  have hhomogeneousCoeff (w : ℤ) (p : L)
      (hp : ∀ (k : ℤ) (j : ℕ), (p.coeff k).coeff j ≠ 0 →
        (j : ℤ) * degZ + k * degA = w) (j : ℕ) (k : ℤ) :
      laur.coefficient j k (laur.polynomialMap p) = (p.coeff k).coeff j := by
    by_cases hw : w = (j : ℤ) * degZ + k * degA
    · subst w
      rw [laur.polynomialMap_eq _ ⟨p, hp⟩]
      exact laur.coefficient_eq j k _ ⟨p, hp⟩
        (TauCeti.ModuleTower.coe_toLimQuotients_apply ..)
    · rw [laur.polynomialMap_eq w ⟨p, hp⟩, laur.coefficient_eq_zero j k w _ hw]
      exact (not_ne_iff.mp (fun hn => hw (hp k j hn).symm)).symm
  have hscalar : ∀ (j : ℕ) (k : ℤ) (p : L),
      laur.1.2.2 j k (laur.polynomialMap p) = (p.coeff k).coeff j := by
    intro j k p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    | C_mul_T n p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      | monomial i r =>
        refine hhomogeneousCoeff ((i : ℤ) * degZ + n * degA) _ ?_ j k
        intro l t hn
        rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply] at hn
        split_ifs at hn with hl
        · subst l
          rw [Polynomial.coeff_monomial_apply] at hn
          split_ifs at hn with ht
          · subst t
            rfl
          · exact (hn rfl).elim
        · exact (hn (Polynomial.coeff_zero t)).elim
  have hnatural : ∀ (q : M_tgt) (mb : BulkIndex[d]) (x : ConePoly[R, L, M_tgt, d]),
      coneTensorCoefficient (S := S) d q mb (E x) =
        laur.polynomialMap (coneTensorCoefficient (S := L) d q mb x) := by
    intro q mb x
    exact coneTensorCoefficient_map d q mb laur.polynomialMap.toLinearMap x
  refine ⟨hgraded, ?_, ?_⟩
  · intro w a j k q mb
    change laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (E (Fraw a.1))) = _
    rw [hnatural, hscalar]
  · intro hweight n x hx
    change x ∈ (src.J n).restrictScalars R at hx
    rw [src.J_eq n] at hx
    let J := (tgt.J n).restrictScalars R
    let C := J.comap (E.comp Fraw).toLinearMap
    change x ∈ C
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨p, m, b, rfl, hm⟩
    let D := (C.comap ((TensorProduct.mk R _ _).flip b)).comap (TensorProduct.mk R _ _ p)
    change m ∈ D
    refine (Submodule.span_le.mpr ?_) (AddMonoidAlgebra.mem_span_support_coeff m)
    rintro _ ⟨c, hc, rfl⟩
    change E (Fraw ((p ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] b)) ∈
      (tgt.J n).restrictScalars R
    rw [hsingle, tgt.J_eq n]
    refine Submodule.subset_span ⟨_, _, b, rfl, hm.imp ?_ id⟩
    intro hhigh
    apply AddMonoidAlgebra.mem_supported.mpr
    intro a ha
    have heq : a = π c := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
    subst a
    change ((n + 1 : ℕ) : ℝ) ≤ wtTgt (π c)
    rw [← hweight c]
    exact AddMonoidAlgebra.mem_supported.mp hhigh hc

end HodgeAtoms.BlowupCoefficientRings

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_poly_filtration_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.quotient_tower_injective_of_coefficients
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- Any degreewise `R`-linear map between compatible quotient sequences over a commutative ring `R`
whose surviving target coefficients match those of the polynomial substitution `coneToLaurentPolyMap`
is injective whenever `c ↦ (π c, ν c)` is injective. -/
@[blueprint "cone_to_laurent_injective"]
theorem coneToLaurentInjective
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (coeff : ℕ → ℤ → S →ₗ[R] R)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c)))
    (w : ℤ)
    (f : (src.quotData.quotientTower w).lim →ₗ[R] (tgt.quotData.quotientTower w).lim)
    (hmatch : ∀ (N j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      wtTgt q < ((N + 1 : ℕ) : ℝ) →
      ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      letI : Ring ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] BulkPoly[R, d]) := inferInstance
      letI : Algebra R ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] BulkPoly[R, d]) := inferInstance
      letI : Ring ((S ⊗[R] AddMonoidAlgebra R M_tgt) ⊗[R] BulkPoly[R, d]) := inferInstance
      letI : Algebra R ((S ⊗[R] AddMonoidAlgebra R M_tgt) ⊗[R] BulkPoly[R, d]) := inferInstance
      quotientTowerCoefficientMatches src.quotData tgt.quotData w f N
        (fun a : src.grading w =>
          ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
            (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff k).coeff j)
        (fun b : tgt.grading w => coeff j k (coneTensorCoefficient (S := S) d q mb b.1))) :
    Function.Injective f := by
  classical
  let survives (n : ℕ) (mb : BulkIndex[d]) : Prop :=
    (∀ b : EvenIdx[d], (b.1.1 ≤ n + 1 → mb.1 b < n + 1) ∧
      (n + 1 < b.1.1 → mb.1 b = 0)) ∧
    (∀ b ∈ mb.2, b.1.1 ≤ n + 1 ∧ 0 < n)
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  let A := ((Polynomial.basisMonomials R).tensorProduct
    (AddMonoidAlgebra.basis M_src R)).tensorProduct B
  have coeff_tmul {U : Type} [AddCommGroup U] [Module R U]
      {M : Type} [AddCommMonoid M] (c : M) (mb : BulkIndex[d])
      (p : U) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]) :
      coneTensorCoefficient d c mb ((p ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • (m.coeff c • p) := by
    simp [coneTensorCoefficient, B, TensorProduct.map_tmul]
  have subst_tmul (p : Polynomial R) (c : M_src) (b : BulkPoly[R, d]) :
      coneToLaurentPolyMap R π ν BulkPoly[R, d]
        ((p ⊗ₜ[R] AddMonoidAlgebra.single c 1) ⊗ₜ[R] b) =
      ((LaurentPolynomial.C p * LaurentPolynomial.T (ν c)) ⊗ₜ[R]
        AddMonoidAlgebra.single (π c) 1) ⊗ₜ[R] b := by
    simp only [coneToLaurentPolyMap, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
      AddMonoidAlgebra.lift_single, one_smul]
    change ((LaurentPolynomial.C p ⊗ₜ[R] (1 : AddMonoidAlgebra R M_tgt)) *
      (LaurentPolynomial.T (ν c) ⊗ₜ[R] AddMonoidAlgebra.single (π c) 1)) ⊗ₜ[R] b = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have subst_coeff (j : ℕ) (c : M_src) (mb : BulkIndex[d]) (p : _) :
      ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d (π c) mb
        (coneToLaurentPolyMap R π ν BulkPoly[R, d] p)).coeff (ν c)).coeff j =
      (coneTensorCoefficient (S := Polynomial R) d c mb p).coeff j := by
    let laurentCoeff : LaurentPolynomial (Polynomial R) →ₗ[R] Polynomial R :=
      (Finsupp.lapply (ν c)).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
    let left := (Polynomial.lcoeff R j).comp
      (laurentCoeff.comp ((coneTensorCoefficient d (π c) mb).comp
        (coneToLaurentPolyMap R π ν BulkPoly[R, d]).toLinearMap))
    let right := (Polynomial.lcoeff R j).comp (coneTensorCoefficient d c mb)
    suffices h : left = right from LinearMap.congr_fun h p
    apply A.ext
    rintro ⟨⟨i, c'⟩, mb'⟩
    change ((coneTensorCoefficient d (π c) mb
      (coneToLaurentPolyMap R π ν BulkPoly[R, d] (A ((i, c'), mb')))).coeff (ν c)).coeff j =
      (coneTensorCoefficient d c mb (A ((i, c'), mb'))).coeff j
    simp only [A, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, subst_tmul,
      coeff_tmul, ← LaurentPolynomial.single_eq_C_mul_T]
    let r := B.repr (B mb') mb
    let p₀ := Polynomial.basisMonomials R i
    change (laurentCoeff (r • ((AddMonoidAlgebra.single (π c') (1 : R)).coeff (π c) •
      AddMonoidAlgebra.single (ν c') p₀))).coeff j =
      (r • ((AddMonoidAlgebra.single c' (1 : R)).coeff c • p₀)).coeff j
    rw [map_smul, map_smul]
    change (r • ((AddMonoidAlgebra.single (π c') (1 : R)).coeff (π c) •
      (AddMonoidAlgebra.single (ν c') p₀).coeff (ν c))).coeff j = _
    by_cases hπ : π c' = π c
    · by_cases hν : ν c' = ν c
      · have hc : c' = c := hinj (Prod.ext hπ hν)
        subst c'
        simp [-LaurentPolynomial.single_eq_C_mul_T]
      · have hc : c' ≠ c := fun h => hν (congrArg ν h)
        simp [-LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, hc, hν]
    · have hc : c' ≠ c := fun h => hπ (congrArg π h)
      simp [hc, hπ]
  let survivesIndex (L : ℕ) (i : (ℕ × M_src) × BulkIndex[d]) : Prop :=
    wtSrc i.1.2 < ((L + 1 : ℕ) : ℝ) ∧ survives L i.2
  let oldCoefficient (i : (ℕ × M_src) × BulkIndex[d]) : src.grading w →ₗ[R] R :=
    (Polynomial.lcoeff R i.1.1).comp
      ((coneTensorCoefficient d i.1.2 i.2).comp (src.grading w).subtype)
  refine quotientTowerInjectiveOfCoefficients src.quotData tgt.quotData w f
    survivesIndex oldCoefficient ?_ ?_
  · intro L a
    change a.1 ∈ src.J L ↔ _
    constructor
    · intro ha
      rintro ⟨⟨j, c⟩, mb⟩ h
      exact (conePolyFiltrationCoefficients src L a.1).mp ha j c mb h.1 h.2
    · intro h
      exact (conePolyFiltrationCoefficients src L a.1).mpr
        (fun j c mb hc hb => h ((j, c), mb) ⟨hc, hb⟩)
  · rintro L ⟨⟨j, c⟩, mb⟩ h
    obtain ⟨n, hn⟩ := exists_nat_gt (wtTgt (π c))
    let N := max L n
    have hLN : L ≤ N := le_max_left _ _
    have hw : wtTgt (π c) < ((N + 1 : ℕ) : ℝ) :=
      hn.trans_le (by exact_mod_cast (le_max_right L n).trans (Nat.le_succ N))
    have hsurv : survives N mb := by
      have hbulk : survives L mb := h.2
      obtain ⟨he, ho⟩ := hbulk
      refine ⟨fun b => ⟨?_, ?_⟩, fun b hm => ?_⟩
      · intro _
        by_cases h : b.1.1 ≤ L + 1
        · have := (he b).1 h
          omega
        · rw [(he b).2 (by omega)]
          omega
      · intro h
        exact (he b).2 (by omega)
      · obtain ⟨h₁, h₂⟩ := ho b hm
        exact ⟨by omega, by omega⟩
    let newCoefficient : tgt.grading w →ₗ[R] R :=
      (coeff j (ν c)).comp ((coneTensorCoefficient d (π c) mb).comp (tgt.grading w).subtype)
    refine ⟨N, newCoefficient, ?_⟩
    have hm := hmatch N j (ν c) (π c) mb hw hsurv
    have hold :
        (fun a : src.grading w =>
          ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d (π c) mb
            (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff (ν c)).coeff j) =
        (oldCoefficient ((j, c), mb) : src.grading w → R) := by
      funext a
      exact subst_coeff j c mb a.1
    rw [hold] at hm
    exact hm

end HodgeAtoms.BlowupCoefficientRings

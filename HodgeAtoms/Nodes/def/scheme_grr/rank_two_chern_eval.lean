module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.line_operator.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The value at a finite locally free module of a polynomial in two Chern classes,
written as a sum of monomials in the first two Chern classes with tensor coefficients. -/
theorem chernEval_fin_two_eq_sum (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    (P : MvPolynomial (Fin 2) ℚ) :
    chernEval C sX E P =
      ∑ m ∈ P.support, (P.coeff m) ⊗ₜ[ℤ]
        ((TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) ^ (m 0) *
          (TotalChowClass.homComponent 2 (totalChernClassOfModule C sX E)) ^ (m 1)) := by
  have hmono : ∀ m : Fin 2 →₀ ℕ,
      chernPolynomialClass C sX E
          (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1) =
        (TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) ^ (m 0) *
          (TotalChowClass.homComponent 2 (totalChernClassOfModule C sX E)) ^ (m 1) := by
    intro m
    have hmap : m.mapDomain (fun i => some (Nat.succPNat i.val)) =
        ∑ i ∈ m.support, Finsupp.single (some (Nat.succPNat i.val)) (m i) := by
      ext j
      simp only [Finsupp.mapDomain_apply, Finsupp.finsetSum_apply, Finsupp.sum]
    have hX : (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1 :
          MvPolynomial (Option ℕ+) ℤ) =
        ∏ i ∈ m.support, (MvPolynomial.X (some (Nat.succPNat i.val)) :
          MvPolynomial (Option ℕ+) ℤ) ^ (m i) := by
      calc (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1 :
            MvPolynomial (Option ℕ+) ℤ)
          = MvPolynomial.monomial
              (∑ i ∈ m.support, Finsupp.single (some (Nat.succPNat i.val)) (m i))
              (∏ _i ∈ m.support, (1 : ℤ)) := by rw [hmap, Finset.prod_const_one]
        _ = ∏ i ∈ m.support, MvPolynomial.monomial
              (Finsupp.single (some (Nat.succPNat i.val)) (m i)) (1 : ℤ) :=
            MvPolynomial.monomial_sum_prod _ _ _
        _ = ∏ i ∈ m.support, (MvPolynomial.X (some (Nat.succPNat i.val)) :
              MvPolynomial (Option ℕ+) ℤ) ^ (m i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [show (MvPolynomial.X (some (Nat.succPNat i.val)) :
                  MvPolynomial (Option ℕ+) ℤ) =
                MvPolynomial.monomial (Finsupp.single (some (Nat.succPNat i.val)) 1) 1 from rfl,
              MvPolynomial.monomial_pow]
            simp
    rw [hX, Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff] at hi; simp [hi]), Fin.prod_univ_two,
      map_mul, map_pow, map_pow, chernPolynomialClass_X_some, chernPolynomialClass_X_some]
    rfl
  rw [chernEval_eq]
  exact Finset.sum_congr rfl fun m _ => by rw [hmono m]

/-- The line operator of a finite locally free module is the degree one cap operator
of the tensor of `1` with its first Chern class. -/
theorem lineCap_eq_tmul (L : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L] :
    lineCap C sX L =
      totalCap C sX 1 ((1 : ℚ) ⊗ₜ[ℤ]
        TotalChowClass.homComponent 1 (totalChernClassOfModule C sX L)) := by
  rw [lineCap_eq]
  have hX : chernEval C sX L (MvPolynomial.X (0 : Fin 1)) =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX L) := by
    rw [chernEval_eq, MvPolynomial.support_X]
    simp only [Finset.sum_singleton, MvPolynomial.coeff_X, Finsupp.mapDomain_single]
    split_ifs with h
    · congr 1
      show chernPolynomialClass C sX L
          (MvPolynomial.X (some (Nat.succPNat ((0 : Fin 1).val)))) =
        TotalChowClass.homComponent 1 (totalChernClassOfModule C sX L)
      rw [chernPolynomialClass_X_some]
      rfl
    · exact (h trivial).elim
  rw [hX]

end HodgeAtoms.SchemeGRR

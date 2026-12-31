module

public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.chern_eval
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterMultiplicative

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- Expanding the monomials of a product of polynomials at `E` over pairs of monomials. -/
theorem cap_chernEval_mul_expand (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (P Q : MvPolynomial (Fin r) ℚ) (k : ℕ) :
    (∑ m ∈ (P * Q).support,
      rationalChowCap C (gysinSystemOfInvertible C) sX k
        (((P * Q).coeff m) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
          (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)))) =
    ∑ q ∈ P.support ×ˢ Q.support,
      rationalChowCap C (gysinSystemOfInvertible C) sX k
        ((P.coeff q.1 * Q.coeff q.2) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
          (chernPolynomialClass C sX E
            (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
          chernPolynomialClass C sX E
            (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
  classical
  have hfact : ∀ a b : Fin r →₀ ℕ,
      chernPolynomialClass C sX E
        (MvPolynomial.monomial ((a + b).mapDomain fun i => some (Nat.succPNat i.val)) 1) =
      chernPolynomialClass C sX E
        (MvPolynomial.monomial (a.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
      chernPolynomialClass C sX E
        (MvPolynomial.monomial (b.mapDomain fun i => some (Nat.succPNat i.val)) 1) := by
    intro a b
    have hm : (MvPolynomial.monomial ((a + b).mapDomain fun i => some (Nat.succPNat i.val))
        (1 : ℤ)) =
        MvPolynomial.monomial (a.mapDomain fun i => some (Nat.succPNat i.val)) 1 *
        MvPolynomial.monomial (b.mapDomain fun i => some (Nat.succPNat i.val)) 1 := by
      rw [Finsupp.mapDomain_add, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hm, map_mul]
  have hterm_expand : ∀ m : Fin r →₀ ℕ,
      rationalChowCap C (gysinSystemOfInvertible C) sX k
        (((P * Q).coeff m) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
          (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        rationalChowCap C (gysinSystemOfInvertible C) sX k
          ((P.coeff q.1 * Q.coeff q.2) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
            chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
    intro m
    rw [MvPolynomial.coeff_mul, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hΦ : chernPolynomialClass C sX E
        (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1) =
        chernPolynomialClass C sX E
          (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
        chernPolynomialClass C sX E
          (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1) := by
      rw [← hq]
      exact hfact q.1 q.2
    rw [hΦ]
  have hsub : (P * Q).support ⊆ (P.support ×ˢ Q.support).image (fun q => q.1 + q.2) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨h1', h2'⟩ := mul_ne_zero_iff.mp hne
    exact Finset.mem_image.mpr ⟨q, Finset.mem_product.mpr
      ⟨MvPolynomial.mem_support_iff.mpr h1', MvPolynomial.mem_support_iff.mpr h2'⟩, hq⟩
  have hG : ∀ q : (Fin r →₀ ℕ) × (Fin r →₀ ℕ), q.1 ∉ P.support ∨ q.2 ∉ Q.support →
      rationalChowCap C (gysinSystemOfInvertible C) sX k
        ((P.coeff q.1 * Q.coeff q.2) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
          (chernPolynomialClass C sX E
            (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
          chernPolynomialClass C sX E
            (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) = 0 := by
    intro q hq
    rcases hq with h | h
    · simp only [MvPolynomial.notMem_support_iff.mp h, zero_mul,
        TensorProduct.zero_tmul, map_zero]
    · simp only [MvPolynomial.notMem_support_iff.mp h, mul_zero,
        TensorProduct.zero_tmul, map_zero]
  calc (∑ m ∈ (P * Q).support,
        rationalChowCap C (gysinSystemOfInvertible C) sX k
          (((P * Q).coeff m) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))))
      = ∑ m ∈ (P.support ×ˢ Q.support).image (fun q => q.1 + q.2),
        rationalChowCap C (gysinSystemOfInvertible C) sX k
          (((P * Q).coeff m) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) :=
        Finset.sum_subset hsub (fun m _ hm => by
          simp only [MvPolynomial.notMem_support_iff.mp hm,
            TensorProduct.zero_tmul, map_zero])
    _ = ∑ m ∈ (P.support ×ˢ Q.support).image (fun q => q.1 + q.2),
        ∑ q ∈ (P.support ×ˢ Q.support).filter (fun q => q.1 + q.2 = m),
          rationalChowCap C (gysinSystemOfInvertible C) sX k
            ((P.coeff q.1 * Q.coeff q.2) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
              (chernPolynomialClass C sX E
                (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
              chernPolynomialClass C sX E
                (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hterm_expand m]
        refine (Finset.sum_subset ?_ ?_).symm
        · intro q hq
          rw [Finset.mem_filter] at hq
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hq.2
        · intro q hqanti hqnot
          refine hG q ?_
          by_contra hcon
          push_neg at hcon
          exact hqnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hcon,
            Finset.HasAntidiagonal.mem_antidiagonal.mp hqanti⟩)
    _ = ∑ q ∈ P.support ×ˢ Q.support,
        rationalChowCap C (gysinSystemOfInvertible C) sX k
          ((P.coeff q.1 * Q.coeff q.2) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
            chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) :=
        Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩) _

/-- The cap product of a product of two monomial classes, in degree `k`. -/
theorem cap_monomial_mul (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (P Q : MvPolynomial (Fin r) ℚ) (a b : Fin r →₀ ℕ) (k : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sX k
        ((P.coeff a * Q.coeff b) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
          (chernPolynomialClass C sX E
            (MvPolynomial.monomial (a.mapDomain fun i => some (Nat.succPNat i.val)) 1) *
          chernPolynomialClass C sX E
            (MvPolynomial.monomial (b.mapDomain fun i => some (Nat.succPNat i.val)) 1))) =
      ∑ j ∈ Finset.range (k + 1),
        rationalChowCap C (gysinSystemOfInvertible C) sX ((k - j : ℕ) : ℤ)
          (P.coeff a ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX (k - j)
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (a.mapDomain fun i => some (Nat.succPNat i.val)) 1))) *
        rationalChowCap C (gysinSystemOfInvertible C) sX j
          (Q.coeff b ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX j
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (b.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
  have h1 : ∀ (t : ℕ) (c : TotalChowClass C sX),
      TotalChowClass.componentAddHom C sX t c = c t := fun t c => rfl
  rw [h1, rationalChowCap_tmul_mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1

/-- The degree-`k` part of a product of polynomials at `E` is the sum over `i + j = k` of the
products of the degree-`i` and degree-`j` parts. -/
theorem totalCap_chernEval_mul (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] {r : ℕ}
    (P Q : MvPolynomial (Fin r) ℚ) (k : ℕ) :
    totalCap C sX k (chernEval C sX E (P * Q)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C sX p.1 (chernEval C sX E P) * totalCap C sX p.2 (chernEval C sX E Q) := by
  classical
  have hswap : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C sX p.2 (chernEval C sX E P) * totalCap C sX p.1 (chernEval C sX E Q)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C sX p.1 (chernEval C sX E P) * totalCap C sX p.2 (chernEval C sX E Q) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      omega
    · intro a₁ _ a₂ _ h
      have h' := Prod.ext_iff.mp h
      exact Prod.ext h'.2 h'.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      omega
    · intro p _
      rfl
  calc totalCap C sX k (chernEval C sX E (P * Q))
      = ∑ m ∈ (P * Q).support,
        rationalChowCap C (gysinSystemOfInvertible C) sX k
          (((P * Q).coeff m) ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX k
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) :=
        totalCap_chernEval_eq C sX E (P * Q) k
    _ = ∑ q ∈ P.support ×ˢ Q.support, ∑ j ∈ Finset.range (k + 1),
        rationalChowCap C (gysinSystemOfInvertible C) sX ((k - j : ℕ) : ℤ)
          (P.coeff q.1 ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX (k - j)
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1))) *
        rationalChowCap C (gysinSystemOfInvertible C) sX j
          (Q.coeff q.2 ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX j
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
        rw [cap_chernEval_mul_expand]
        refine Finset.sum_congr rfl fun q _ => ?_
        exact cap_monomial_mul C sX E P Q q.1 q.2 k
    _ = ∑ j ∈ Finset.range (k + 1), ∑ q ∈ P.support ×ˢ Q.support,
        rationalChowCap C (gysinSystemOfInvertible C) sX ((k - j : ℕ) : ℤ)
          (P.coeff q.1 ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX (k - j)
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.1.mapDomain fun i => some (Nat.succPNat i.val)) 1))) *
        rationalChowCap C (gysinSystemOfInvertible C) sX j
          (Q.coeff q.2 ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX j
            (chernPolynomialClass C sX E
              (MvPolynomial.monomial (q.2.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
        rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (k + 1),
        (∑ a ∈ P.support,
          rationalChowCap C (gysinSystemOfInvertible C) sX ((k - j : ℕ) : ℤ)
            (P.coeff a ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX (k - j)
              (chernPolynomialClass C sX E
                (MvPolynomial.monomial (a.mapDomain fun i => some (Nat.succPNat i.val)) 1)))) *
        (∑ b ∈ Q.support,
          rationalChowCap C (gysinSystemOfInvertible C) sX j
            (Q.coeff b ⊗ₜ[ℤ] TotalChowClass.componentAddHom C sX j
              (chernPolynomialClass C sX E
                (MvPolynomial.monomial (b.mapDomain fun i => some (Nat.succPNat i.val)) 1)))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = ∑ j ∈ Finset.range (k + 1),
        totalCap C sX (k - j) (chernEval C sX E P) * totalCap C sX j (chernEval C sX E Q) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← totalCap_chernEval_eq, ← totalCap_chernEval_eq]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C sX p.2 (chernEval C sX E P) * totalCap C sX p.1 (chernEval C sX E Q) :=
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => totalCap C sX b (chernEval C sX E P) *
            totalCap C sX a (chernEval C sX E Q)) k).symm
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C sX p.1 (chernEval C sX E P) * totalCap C sX p.2 (chernEval C sX E Q) :=
        hswap

end HodgeAtoms.SchemeGRR

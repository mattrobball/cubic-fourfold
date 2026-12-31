module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.exists_of_scalar_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.parameter_values.bulkExponentDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_exponent
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_monomial_parity

/-!
A homogeneous point of a finite-dimensional graded space, given by its coefficients on curve
classes, Laurent exponents and bulk monomials, has homogeneous coordinates in the completed
cone-bulk ring with exactly these coefficients.
-/

public section

open scoped BigOperators TensorProduct DirectSum

set_option quotPrecheck false
set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "expo[" enum "," ν "]" =>
  ((Prod.fst ν).sum (fun n k => Finsupp.single (enum (Subtype.val n)) k) +
    ∑ n ∈ Prod.snd ν, Finsupp.single (enum (Subtype.val n)) 1)
local notation "sign[" w "," enum "," ν "]" =>
  bulkKoszulSign w (List.map (fun n => enum (Subtype.val n)) (Finset.sort (Prod.snd ν))).get

/-- Homogeneous coordinates of a point with prescribed signed coefficients. -/
theorem finiteSlice_point_elements
    {du : ℤ} (hdu : du ≠ 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      (_hfin : ∀ B : ℝ, {b : M | wt b < B}.Finite)
      {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_hG : IsActualConeBulkStructure data e grading parity F)
      {J : Type} [LinearOrder J] (val : M → Λ) (_hval : Function.Injective val) (enum : Pos ≃ J)
      (θ : J → ℤ) (_hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
      {H L : Type} [AddCommGroup H] [Module ℂ H] (b : Module.Basis L ℂ H) (deg : L → ℕ)
      (pt : Λ × ℤ → (J →₀ ℕ) → H)
      (_hsupp : ∀ l m, pt l m ≠ 0 → l.1 ∈ Set.range val ∧ ∀ a, Odd (d (enum.symm a)) → m a ≤ 1)
      (_hdeg : ∀ β k m i, b.repr (pt (val β, k) m) i ≠ 0 →
        (deg i : ℤ) + (degM β + k * du) + m.sum (fun a n => (n : ℤ) * θ a) = 2)
      (_heven : ∀ β k m i, b.repr (pt (val β, k) m) i ≠ 0 → Even (degM β + k * du)),
      ∃ u : L → A, (∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2))) ∧
        ∀ i n l m, productCoeffLinear laur data e val enum.symm n l m (u i) =
          if n = 0 then b.repr (pt l m) i else 0 := by
  classical
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro data hfin A _ _ e grading _ parity F hG J _ val hval enum θ hθ H L _ _ b deg pt hsupp hdeg
    heven
  have hsum : ∀ ν : Idx[d], (expo[enum,ν] : J →₀ ℕ).sum (fun a n => (n : ℤ) * θ a) =
      (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 :=
    fun ν => sum_exponent_mul_bulk enum θ hθ ν
  let v : L → M → Idx[d] → ℤ → ℂ := fun i β ν k =>
    (sign[θ,enum,ν] : ℂ) * b.repr (pt (val β, k) expo[enum,ν]) i
  have hv : ∀ i β (ν : Idx[d]) k, v i β ν k ≠ 0 →
      k * du + degM β + (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
          2 - (deg i : ℤ) ∧
        (CountableSuperPolynomialAlgebra.monomialBidegree d ν).2 = ((deg i : ℤ) : ZMod 2) := by
    intro i β ν k hne
    have hr : b.repr (pt (val β, k) expo[enum,ν]) i ≠ 0 := right_ne_zero_of_mul hne
    have h := hdeg β k _ i hr
    rw [hsum] at h
    have h' : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
        2 - (deg i : ℤ) - (degM β + k * du) := by linarith
    refine ⟨by linarith, ?_⟩
    rw [← CountableSuperPolynomialAlgebra.monomialBidegree_parity, h']
    obtain ⟨t, ht⟩ := heven β k _ i hr
    rw [ht]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    have hdbl : ∀ x : ZMod 2, x + x = 0 := by decide
    push_cast
    rw [hdbl, sub_zero, h2, zero_sub, hneg]
  choose u hu hcoeff using fun i => exists_coneBulk_of_scalarFamily hdu laur data hfin e grading
    parity F hG (2 - (deg i : ℤ)) ((deg i : ℤ) : ZMod 2) (v i) (hv i)
  refine ⟨u, hu, fun i n l m => ?_⟩
  by_cases hm : ∀ a, Odd (d (enum.symm a)) → m a ≤ 1
  · by_cases hl : l.1 ∈ Set.range val
    · obtain ⟨β, hβ⟩ := hl
      obtain ⟨l1, k⟩ := l
      obtain rfl : val β = l1 := hβ
      obtain ⟨ν, rfl⟩ := finiteSlice_exponent_surjective enum m hm
      rw [finiteSlice_signed_exponent laur data e val hval enum θ hθ n β k ν (u i), hcoeff]
      split_ifs
      · rw [← mul_assoc, ← Int.cast_mul, QRR.bulkKoszulSign_mul_self, Int.cast_one, one_mul]
      · rw [mul_zero]
    · have h0 : pt l m = 0 := by
        by_contra hne
        exact hl (hsupp l m hne).1
      rw [productCoeffLinear_apply, productCoeffFun_eq, dite_eq_right hl, h0]
      simp
  · have h0 : pt l m = 0 := by
      by_contra hne
      exact hm (hsupp l m hne).2
    have hrep : ∃ j, Odd (d (enum.symm j)) ∧ 1 < m j := by
      push Not at hm
      exact hm
    rw [productCoeffLinear_apply, productCoeffFun_eq, h0]
    by_cases hl : l.1 ∈ Set.range val
    · rw [dite_eq_left hl, ite_eq_left hrep]
      simp
    · rw [dite_eq_right hl]
      simp

end HodgeAtoms

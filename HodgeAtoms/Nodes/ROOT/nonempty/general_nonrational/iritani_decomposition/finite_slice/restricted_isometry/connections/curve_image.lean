module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.coefficient_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

/-!
A continuous substitution of the bulk variables sends a curve monomial, given by its signed
coefficients, to the curve monomial of a second presentation of the target ring.
-/

public section

open CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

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

/-- Only the empty bulk monomial has exponent zero. -/
private theorem exponent_eq_zero {J : Type} {d : Pos → ℕ} (enum : Pos ≃ J) (ν : Idx[d])
    (h : (expo[enum,ν] : J →₀ ℕ) = 0) : ν = (0, ∅) := by
  have h1 := (add_eq_zero.mp h).1
  have h2 := (add_eq_zero.mp h).2
  refine Prod.ext (Finsupp.ext fun n => ?_) (Finset.eq_empty_of_forall_notMem fun n hn => ?_)
  · by_contra hn
    have h3 := Finset.sum_eq_zero_iff.mp h1 n (Finsupp.mem_support_iff.mpr hn)
    exact hn (Finsupp.single_eq_zero.mp h3)
  · exact one_ne_zero (Finsupp.single_eq_zero.mp (Finset.sum_eq_zero_iff.mp h2 n hn))

private theorem sign_nil {J : Type} [LinearOrder J] (w : J → ℤ) :
    ∀ l : List J, l = [] → bulkKoszulSign w l.get = 1 := by
  rintro _ rfl
  exact bulkKoszulSign_empty w _

/-- An element whose signed coefficients are those of one curve monomial has the coefficients of
this monomial. -/
private theorem coefficient_of_signed
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommGroup Λ] {M : AddSubmonoid Λ}
    {f : M →+ ℤ} {w : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance f w d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ {J : Type} [LinearOrder J] (enum : Pos ≃ J) (a : Λ) (k₀ : ℤ)
      (x : coneBulkCompletedAlgebra data),
      (∀ n l m, productCoeffLinear laur data AlgEquiv.refl (fun β : M => β.val) enum.symm n l m x =
        if n = 0 ∧ l = (a, k₀) ∧ m = 0 then 1 else 0) →
      ∀ q mb j k, laur.presentation.coefficient j k (coneBulkCoefficient data q mb x) =
        if q.val = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = k₀ then 1 else 0 := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro J _ enum a k₀ x hx q mb j k
  have hs := finiteSlice_signed_exponent laur data AlgEquiv.refl (fun β : M => β.val)
    Subtype.val_injective enum (fun i => 2 - (d (enum.symm i) : ℤ))
    (fun n => by rw [enum.symm_apply_apply]) j q k mb x
  rw [hx] at hs
  have hsq := QRR.bulkKoszulSign_mul_self (fun i => 2 - (d (enum.symm i) : ℤ))
    (List.map (fun n : {a : Pos // Odd (d a)} => enum n.val) (Finset.sort mb.2)).get
  have hsq' : (sign[(fun i => 2 - (d (enum.symm i) : ℤ)),enum,mb] : ℂ) *
      (sign[(fun i => 2 - (d (enum.symm i) : ℤ)),enum,mb] : ℂ) = 1 := by
    rw [← Int.cast_mul, hsq, Int.cast_one]
  by_cases h : q.val = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = k₀
  · obtain ⟨hq, rfl, hj, hk⟩ := h
    rw [ite_eq_left ⟨hq, rfl, hj, hk⟩]
    have hsign : (sign[(fun i => 2 - (d (enum.symm i) : ℤ)),enum,((0, ∅) : Idx[d])] : ℤ) = 1 :=
      sign_nil _ _ (by simp)
    rw [hsign, Int.cast_one, one_mul] at hs
    refine Eq.trans hs.symm (ite_eq_left ⟨hj, Prod.ext hq hk, ?_⟩)
    simp
  · rw [ite_eq_right h]
    have h0 : ¬(j = 0 ∧ ((fun β : M => β.val) q, k) = (a, k₀) ∧ (expo[enum,mb] : J →₀ ℕ) = 0) :=
      fun h' => h ⟨congrArg Prod.fst h'.2.1, exponent_eq_zero enum mb h'.2.2, h'.1,
        congrArg Prod.snd h'.2.1⟩
    rw [ite_eq_right h0] at hs
    have h2 := congrArg (fun y => (sign[(fun i => 2 - (d (enum.symm i) : ℤ)),enum,mb] : ℂ) * y) hs
    rw [mul_zero, ← mul_assoc, hsq', one_mul] at h2
    exact h2.symm

/-- Curve monomials with prescribed exponents go to the curve monomials with the same exponents in a
presentation of the target ring by an equal completion package. -/
theorem finiteSlice_curve_image
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommGroup Λ] {M : AddSubmonoid Λ}
    {f : M →+ ℤ} {w v : M →+ ℝ} {d t : Pos → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f v t)
    (tc : Σ (Q : AddSubmonoid Λ) (degQ : Q →+ ℤ) (eQ : Q →+ ℝ),
      @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 Q _ degQ eQ t)
    (htc : tc = ⟨M, f, v, E⟩) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (m : A = coneBulkCompletedAlgebra E)
      (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
    (∀ x, σ (laurentConeBulkScalar du laur M f w d D x) =
      laurentConeBulkScalar du laur M f v t E x) →
    (∀ k, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
      (laurentConeBulkGenerators du laur M f v t E).2.2.1 k) →
    ∀ {J : Type} [LinearOrder J] (enum : Pos ≃ J) (a : Λ) (k₀ : ℤ)
      (x : coneBulkCompletedAlgebra D) (y : A),
      (∀ n l m, productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m x =
        if n = 0 ∧ l = (a, k₀) ∧ m = 0 then 1 else 0) →
      (∀ u : coneBulkCompletedAlgebra tc.2.2.2, HEq y u →
        ∀ q mb j k, laur.presentation.coefficient j k (coneBulkCoefficient tc.2.2.2 q mb u) =
          if q.val = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = k₀ then 1 else 0) →
      (eqToIso m).toAlgEquiv.symm (σ x) = y := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  subst htc
  intro A m σ hs hq J _ enum a k₀ x y hx hy
  rw [AlgEquiv.symm_apply_eq]
  exact finiteSlice_coefficient_curve hdu laur D E σ hs hq a k₀ x _
    (coefficient_of_signed laur D enum a k₀ x hx) (hy _ (heq_eqToIso_toAlgEquiv m y))

/-- An element is determined by its signed coefficients when they are those of a curve monomial. -/
theorem finiteSlice_curve_unique
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommGroup Λ] {M : AddSubmonoid Λ}
    {f : M →+ ℤ} {w : M →+ ℝ} {d : Pos → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ {J : Type} [LinearOrder J] (enum : Pos ≃ J) (a : Λ) (k₀ : ℤ)
      (x y : coneBulkCompletedAlgebra D),
      (∀ n l m, productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m x =
        if n = 0 ∧ l = (a, k₀) ∧ m = 0 then 1 else 0) →
      (∀ n l m, productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m y =
        if n = 0 ∧ l = (a, k₀) ∧ m = 0 then 1 else 0) → x = y := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro J _ enum a k₀ x y hx hy
  exact finiteSlice_coefficient_curve hdu laur D D (AlgHom.id ℂ _) (fun _ => rfl) (fun _ => rfl)
    a k₀ x y (coefficient_of_signed laur D enum a k₀ x hx)
    (coefficient_of_signed laur D enum a k₀ y hy)

/-- A sum over curve classes which reads one of them. -/
theorem finiteSlice_curve_sum {Γ : Type} (P : Γ → Prop) (d : Γ) :
    (∑ᶠ δ, if P δ then Pi.single (M := fun _ => ℂ) d (1 : ℂ) δ else 0) = if P d then 1 else 0 := by
  rw [finsum_eq_single _ d, Pi.single_eq_same]
  intro δ hδ
  simp only [Pi.single_eq_of_ne hδ, ite_self]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.coefficient_curve

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.curve_image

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

/-- An element of the completion is determined by having the signed coefficients of one curve
monomial: coefficient one at this curve class and Laurent exponent, and zero elsewhere. -/
theorem finiteSlice_curve_determined
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommGroup Λ] {M : AddSubmonoid Λ}
    {f : M →+ ℤ} {w : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ {J : Type} [LinearOrder J] (enum : {a : ℕ // 0 < a} ≃ J) (a : Λ) (k₀ : ℤ)
      (x y : coneBulkCompletedAlgebra D),
      (∀ n l m,
        ((n = 0 ∧ l = (a, k₀) ∧ m = 0) →
          productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m x = 1) ∧
        (¬(n = 0 ∧ l = (a, k₀) ∧ m = 0) →
          productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m x = 0)) →
      (∀ n l m,
        ((n = 0 ∧ l = (a, k₀) ∧ m = 0) →
          productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m y = 1) ∧
        (¬(n = 0 ∧ l = (a, k₀) ∧ m = 0) →
          productCoeffLinear laur D AlgEquiv.refl (fun β : M => β.val) enum.symm n l m y = 0)) →
      x = y := by
  intro J _ enum a k₀ x y hx hy
  refine finiteSlice_curve_unique hdu laur D enum a k₀ x y (fun n l m => ?_) (fun n l m => ?_)
  · split_ifs with h
    · exact (hx n l m).1 h
    · exact (hx n l m).2 h
  · split_ifs with h
    · exact (hy n l m).1 h
    · exact (hy n l m).2 h

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import Mathlib.Algebra.BigOperators.Finprod

public section

open scoped Classical

namespace HodgeAtoms

/-- Unfolding equation for `bulkFamilyProd`: the pair sum defining the signed
convolution product. -/
theorem bulkFamilyProd_def {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (F G : (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) :
    bulkFamilyProd theta F G s =
      ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2 else 0 := by
  rfl

/-- Unfolding equation for `bulkDerivSign`: `-1` exactly when `theta a` and the
weighted monomial sum are both odd, else `1`. -/
theorem bulkDerivSign_def {J : Type*} (theta : J → ℤ) (a : J) (m : J →₀ ℕ) :
    bulkDerivSign theta a m =
      if Odd (theta a) ∧ Odd (m.sum fun j n => (n : ℤ) * theta j) then -1 else 1 := by
  rfl

/-- Equation for the iterated product on the empty list: the unit family. -/
theorem bulkFamilyProdList_nil {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) :
    bulkFamilyProdList theta ([] : List ((L × (J →₀ ℕ)) → ℂ)) =
      fun s => if s = 0 then (1 : ℂ) else 0 := by
  rfl

/-- Equation for the iterated product on a cons list: one binary product step. -/
theorem bulkFamilyProdList_cons {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (F : (L × (J →₀ ℕ)) → ℂ) (Fs : List ((L × (J →₀ ℕ)) → ℂ)) :
    bulkFamilyProdList theta (F :: Fs) =
      bulkFamilyProd theta F (bulkFamilyProdList theta Fs) := by
  rfl

/-- Unfolding equation for `bulkFamilyDeriv`: the left derivative at `s` is the
left bulk coefficient at `s.2` times the family at `s` shifted by `e_a`. -/
theorem bulkFamilyDeriv_def {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (F : (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) :
    bulkFamilyDeriv theta a F s =
      (fourierLeftBulkCoefficient theta a s.2 : ℂ) *
        F (s.1, s.2 + Finsupp.single a 1) := by
  rfl

/-- Unfolding equation for `bulkFamilyProdTw`: the signed product with the sign of the derivative on
the first factor. -/
theorem bulkFamilyProdTw_def {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (F G : (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) :
    bulkFamilyProdTw theta a F G s =
      ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        if p.1 + p.2 = s then
          (bulkDerivSign theta a p.1.2 : ℂ) * (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2
        else 0 := by
  rfl

/-- The derivative of the empty product vanishes. -/
theorem bulkFamilyProdListDeriv_nil {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) :
    bulkFamilyProdListDeriv theta a ([] : List ((L × (J →₀ ℕ)) → ℂ)) = fun _ => 0 := by
  rfl

/-- The derivative of a product by the signed Leibniz rule for the first factor. -/
theorem bulkFamilyProdListDeriv_cons {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (F : (L × (J →₀ ℕ)) → ℂ) (Fs : List ((L × (J →₀ ℕ)) → ℂ)) :
    bulkFamilyProdListDeriv theta a (F :: Fs) = fun s =>
      bulkFamilyProd theta (bulkFamilyDeriv theta a F) (bulkFamilyProdList theta Fs) s +
        bulkFamilyProdTw theta a F (bulkFamilyProdListDeriv theta a Fs) s := by
  rfl

end HodgeAtoms

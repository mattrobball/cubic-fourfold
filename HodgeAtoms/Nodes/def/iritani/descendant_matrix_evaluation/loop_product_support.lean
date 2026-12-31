module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e ")" =>
  TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id 𝕃 𝕃)) _ e

/-- The support of the Laurent polynomial convolution for a signed Novikov product is finite. -/
theorem descendantLoop_product_support
    {K Λ : Type} [LinearOrder K] [AddCommGroup Λ]
    (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (x y : 𝒮(p, energy))
    (d : D) (m : K →₀ ℕ) (k : ℤ) :
    let get (a : 𝒮(p, energy)) (l : Λ × ℤ) (u : K →₀ ℕ) : LaurentPolynomial ℂ :=
      if h : l.1 ∈ D then ((a.coeff ⟨l.1, h⟩).coeff u).coeff l.2 else 0
    {s : (Λ × ℤ) × (K →₀ ℕ) |
      s.2 ≤ m ∧ get x ((d.val, k) - s.1) (m - s.2) ≠ 0 ∧ get y s.1 s.2 ≠ 0}.Finite := by
  intro get
  classical
  let A := LaurentSeries (LaurentPolynomial ℂ)
  let I := (D × D) × (K →₀ ℕ) × (K →₀ ℕ)
  let X (q : I) : A := (x.coeff q.1.1).coeff q.2.1
  let Y (q : I) : A := (y.coeff q.1.2).coeff q.2.2
  let T : Finset I := (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset ×ˢ
    Finset.HasAntidiagonal.antidiagonal m
  let U (q : I) := Finset.antidiagonal (X q).isPWO_support (Y q).isPWO_support k
  let f (q : Σ _ : I, ℤ × ℤ) := ((q.1.1.2.val, q.2.2), q.1.2.2)
  refine (Finset.finite_toSet ((T.sigma U).image f)).subset ?_
  rintro ⟨⟨l, k2⟩, u⟩ ⟨hu, hx0, hy0'⟩
  by_cases hl : l ∈ D
  · by_cases hd : d.val - l ∈ D
    · let d1 : D := ⟨d.val - l, hd⟩
      let d2 : D := ⟨l, hl⟩
      let q : I := ((d1, d2), (m - u, u))
      have hx : (X q).coeff (k - k2) ≠ 0 := by
        simpa only [get, Prod.mk_sub_mk, dite_eq_left hd, X, q, d1] using hx0
      have hy0 : (Y q).coeff k2 ≠ 0 := by
        simpa only [get, dite_eq_left hl, Y, q, d2] using hy0'
      have hS : (d1, d2) ∈
          (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset :=
        (Set.Finite.mem_toFinset _).mpr
          ⟨Subtype.ext (sub_add_cancel _ _),
            (by intro h0; exact hx (by simp [X, q, h0])),
            (by intro h0; exact hy0 (by simp [Y, q, h0]))⟩
      have hB : (m - u, u) ∈ Finset.HasAntidiagonal.antidiagonal m :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (tsub_add_cancel_of_le hu)
      have hUm : (k - k2, k2) ∈ U q := by
        apply Finset.mem_antidiagonal.mpr
        exact ⟨hx, hy0, sub_add_cancel _ _⟩
      exact Finset.mem_image.mpr ⟨⟨q, (k - k2, k2)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hS, hB⟩, hUm⟩, rfl⟩
    · exact (hx0 (by simp [get, Prod.mk_sub_mk, hd])).elim
  · exact (hy0' (by simp [get, hl])).elim

end HodgeAtoms

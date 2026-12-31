module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.HahnSeries.Map

public noncomputable section

namespace HodgeAtoms

open TauCeti

set_option autoImplicit false
set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For a scalar-valued Novikov series `y` (coefficients in complex Laurent series), there is a
loop-valued Novikov series `b` (coefficients in Laurent polynomials over those Laurent series)
such that multiplying an arbitrary loop series `x` by `b` and extracting the `z`-th loop
coefficient is the same as extracting the `z`-th loop coefficient of `x` and multiplying it by
`y`. -/
theorem loopCoeffHom_mul_embedded
    {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (y : 𝒮(p,e,LaurentSeries ℂ)) :
    ∃ b : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)),
      ∀ x : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)), ∀ z : ℤ,
        loopCoeffHom p e z (x * b) = loopCoeffHom p e z x * y := by
  classical
  let embSCoeff : LaurentSeries ℂ →+* LaurentSeries (LaurentPolynomial ℂ) :=
    HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  have hempSCoeff_coeff : ∀ (f : LaurentSeries ℂ) (k : ℤ),
      (embSCoeff f).coeff k = LaurentPolynomial.C (f.coeff k) := by
    intro f k
    dsimp only [embSCoeff]
    rw [HahnSeries.coeff_mapRingHom]
  have hCcoeff0 : ∀ a : ℂ, (LaurentPolynomial.C a).coeff 0 = a := by
    intro a
    simp
  have hC_inj : Function.Injective (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ) := by
    intro a b h
    have h' := congrArg (fun f : LaurentPolynomial ℂ => f.coeff 0) h
    simpa [hCcoeff0] using h'
  have hemp_support : ∀ Y : LaurentSeries ℂ, (embSCoeff Y).support = Y.support := by
    intro Y
    dsimp only [embSCoeff]
    exact HahnSeries.support_mapRingHom_of_injective Y hC_inj
  let lpCoeff : ℤ → LaurentPolynomial ℂ →+ ℂ := fun z =>
    { toFun := fun f => f.coeff z
      map_zero' := by simp
      map_add' := fun f g => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  let hahnCoeff : ℤ → LaurentSeries ℂ →+ ℂ := fun k =>
    { toFun := fun f => f.coeff k
      map_zero' := HahnSeries.coeff_zero
      map_add' := fun f g => HahnSeries.coeff_add }
  let hahnLoopHom : ℤ → ℤ → LaurentSeries (LaurentPolynomial ℂ) →+ ℂ := fun k z =>
    { toFun := fun f => (f.coeff k).coeff z
      map_zero' := by simp
      map_add' := fun f g => by
        rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  have hscalar : ∀ (X : LaurentSeries (LaurentPolynomial ℂ))
      (Xz Y : LaurentSeries ℂ) (z k : ℤ),
      (∀ a : ℤ, Xz.coeff a = (X.coeff a).coeff z) →
      ((X * embSCoeff Y).coeff k).coeff z = (Xz * Y).coeff k := by
    intro X Xz Y z k hXz
    have hYs : (embSCoeff Y).support ⊆ Y.support := by
      rw [hemp_support Y]
    have hXs : Xz.support ⊆ X.support := by
      intro a ha
      have hne : Xz.coeff a ≠ 0 := by simpa using ha
      have hne' : (X.coeff a).coeff z ≠ 0 := by rw [← hXz a]; exact hne
      by_contra hnot
      have h0 : X.coeff a = 0 := by
        by_contra hneX
        exact hnot (by simpa using hneX)
      rw [h0] at hne'
      simp at hne'
    rw [HahnSeries.coeff_mul_right' Y.isPWO_support hYs]
    rw [HahnSeries.coeff_mul_left' X.isPWO_support hXs]
    change lpCoeff z (∑ ij ∈ Finset.antidiagonal X.isPWO_support Y.isPWO_support k,
      X.coeff ij.1 * (embSCoeff Y).coeff ij.2) =
      ∑ ij ∈ Finset.antidiagonal X.isPWO_support Y.isPWO_support k,
        Xz.coeff ij.1 * Y.coeff ij.2
    rw [map_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    change (X.coeff ij.1 * (embSCoeff Y).coeff ij.2).coeff z = Xz.coeff ij.1 * Y.coeff ij.2
    rw [hempSCoeff_coeff, mul_comm (X.coeff ij.1), LaurentPolynomial.coeff_C_mul,
      hXz ij.1, mul_comm]
  let embS : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
    (novikovSuper_coeff_map p e embSCoeff).choose
  have hemp_coeff : ∀ (a : 𝒮(p,e,LaurentSeries ℂ)) (d : D) (m : K →₀ ℕ),
      ((embS a).coeff d).coeff m = embSCoeff ((a.coeff d).coeff m) :=
    (novikovSuper_coeff_map p e embSCoeff).choose_spec.1
  refine ⟨embS y, ?_⟩
  intro x z
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  by_cases hm : TauCeti.OddSquarefree p m
  · apply HahnSeries.ext
    funext k
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs : ∀ q, q ∈ s ↔ q.1 + q.2 = d := fun q => Set.Finite.mem_toFinset _
    rw [loopCoeffHom_coeff p e z (x * embS y) d m k]
    rw [novikovSuper_coeff_mul x (embS y) d s hs hm]
    rw [novikovSuper_coeff_mul (loopCoeffHom p e z x) y d s hs hm]
    change hahnLoopHom k z (∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2) •
          ((x.coeff q.1).coeff r.1 * ((embS y).coeff q.2).coeff r.2)) =
      hahnCoeff k (∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2) •
          (((loopCoeffHom p e z x).coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul_unit, map_zsmul_unit]
    have hterm :
        hahnLoopHom k z ((x.coeff q.1).coeff r.1 * ((embS y).coeff q.2).coeff r.2) =
          hahnCoeff k (((loopCoeffHom p e z x).coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2) := by
      rw [hemp_coeff y q.2 r.2]
      exact hscalar ((x.coeff q.1).coeff r.1)
        (((loopCoeffHom p e z x).coeff q.1).coeff r.1)
        ((y.coeff q.2).coeff r.2) z k
        (fun a => loopCoeffHom_coeff p e z x q.1 r.1 a)
    rw [hterm]
  · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
      TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]

end HodgeAtoms

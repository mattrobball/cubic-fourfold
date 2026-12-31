module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_first_coefficient
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.signed_pderiv

public noncomputable section
open AlgebraicGeometry TauCeti CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- In a target block, origin normalization does not affect the derivative.
Read the resulting constant-input star column in signed right derivative coordinates. -/
theorem sliceBulk_constant_column
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J] [Fintype J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → (Λ × ℤ))
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)))
    (τ : (Λ × ℤ) → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : (Λ × ℤ), {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : (Λ × ℤ)) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hex : exponent 0 = 0) (hch : character 0 = 1)
    {K : Type} [Fintype K] [Nonempty K]
    (basis : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hδ : ∀ i, ∃ x, basis i = DirectSum.of _ (δ i) x)
    (col : K → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ i, OrdinaryFourierSolutionValue Y theta exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (basis i) else 0) (col i))

    (p : J → ZMod 2) (hp : ∀ a, Odd (theta a) ↔ p a = 1)
    (DX : AddSubmonoid Λ) (e : DX →+ ℝ)
    (i j : K) (T T' : 𝒮(p,e,𝕃))
    (hfirst : ∀ (l : Λ × ℤ) (m : J →₀ ℕ), m ≠ 0 →
      basis.repr (col j l m (-1)) i = (-1 : ℂ) ^ (oddDegree p m * δ i) *
        if h : l.1 ∈ DX then (((T.coeff ⟨l.1,h⟩).coeff m).coeff l.2).coeff 0 else 0)
    (hT : ∀ d m k, ((((T.coeff d).coeff m).coeff k).coeff 0) ≠ 0 →
      (oddDegree p m : ZMod 2) = δ i + (δ j : ZMod 2))
    (a : J) (hd : ∀ d, T'.coeff d = SuperMvPowerSeries.pderiv p (AlgHom.id 𝕃 𝕃) a (T.coeff d))
    (l : Λ × ℤ) (m : J →₀ ℕ) (hm : OddSquarefree p m) :
    let unit (l : Λ × ℤ) (m : J →₀ ℕ) :=
      if l = 0 ∧ m = 0 then Polynomial.C (basis j) else 0
    basis.repr ((bulkStarTauV Y theta exponent character b deg B cor τ unit a l m).coeff 0) i =
      (-1 : ℂ) ^ (oddDegree p (Finsupp.single a 1) * (δ j + 1)) *
      ((-1 : ℂ) ^ (oddDegree p m * δ i) * if h : l.1 ∈ DX then
        (((T'.coeff ⟨l.1,h⟩).coeff m).coeff l.2).coeff 0 else 0) := by
  intro unit
  have heq (r : K) : (fun (x : Λ × ℤ) (u : J →₀ ℕ) =>
      if x = 0 ∧ u = 0 then Polynomial.C (basis r) else 0) =
      fun x u => @ite _ (x = 0 ∧ u = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (x = 0)) (inferInstanceAs (Decidable (u = 0))))
        (Polynomial.C (basis r)) 0 := by
    funext x u
    by_cases hh : x = 0 ∧ u = 0 <;> simp [hh]
  have hcol := (connection_constant_eq_firstCoefficient Y theta exponent character A τ
    hcharAdd hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hτ00 hparity b deg hb B cor
    hIn hex hch basis δ hδ col (fun r => by rw [← heq r]; exact hc r) j).1 a l m
  have hn : ¬ ∃ r, Odd (theta r) ∧ 1 < m r := by
    rintro ⟨r,hr,h⟩
    exact (not_lt_of_ge (oddSquarefree_iff.mp hm r ((hp r).mp hr))) h
  rw [bulkVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ hn,
    Polynomial.coeff_add, bulkDerivV1_coeff_zero, zero_add] at hcol
  have hne : m + Finsupp.single a 1 ≠ 0 := by
    intro he
    have := DFunLike.congr_fun he a
    simp at this
  unfold unit
  rw [heq j, hcol, ← Int.cast_smul_eq_zsmul ℂ, map_smul, Finsupp.smul_apply, smul_eq_mul,
    hfirst l _ hne]
  by_cases hl : l.1 ∈ DX
  · rw [dite_eq_left hl, dite_eq_left hl, hd]
    let f : 𝕃 →+ ℂ :=
      { toFun := fun x => (x.coeff l.2).coeff 0
        map_zero' := by simp
        map_add' := by intro x y; rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]; rfl }
    exact descendant_signed_pderiv theta p hp (T.coeff ⟨l.1,hl⟩) f m a (δ i) (δ j)
      (hT _ _ l.2)
  · simp [hl]
end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_first_coefficient
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_constant_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_star_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_target_convolution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
public noncomputable section
open AlgebraicGeometry TauCeti CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The divisor action on a comparison block is multiplication by the sum of
the classical cup matrix and the weighted first-coefficient matrix. -/
@[blueprint "HodgeAtoms.sliceDivisor_star_block"]
theorem sliceDivisor_star_block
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
    (pick : K → J) (hinj : Function.Injective pick) (δ : J → ℕ) (hδ : ∀ i, ∃ x, basis i = DirectSum.of _ (δ (pick i)) x)
    (col : K → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hc : ∀ i, OrdinaryFourierSolutionValue Y theta exponent character τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (basis i) else 0) (col i))

    (p : J → ZMod 2) (hp : ∀ a, Odd (theta a) ↔ p a = 1)
    (DX : AddSubmonoid Λ) (e : DX →+ ℝ)
    (v : (Λ × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hfin : ∀ (l : (Λ × ℤ)) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) |
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
        (exponent s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite)
    (η : (Λ × ℤ) →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hdiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n)
    (T T' Ψ : Matrix J J 𝒮(p,e,𝕃))
    (hloop : ∀ i j d m k z, z ≠ 0 → ((((T' i j).coeff d).coeff m).coeff k).coeff z = 0)
    (i : K) (j : J) (d : DX) (m : J →₀ ℕ) (k : ℤ) (w : ℕ) (hm : OddSquarefree p m) :
    let get (x : 𝒮(p,e,𝕃)) (l : Λ × ℤ) (u : J →₀ ℕ) (z : ℤ) :=
      if h : l.1 ∈ DX then (((x.coeff ⟨l.1,h⟩).coeff u).coeff l.2).coeff z else 0
    let entry (x : 𝒮(p,e,𝕃)) (l : Λ × ℤ) (u : J →₀ ℕ) (z : ℤ) (r : J) :=
      (-1 : ℂ) ^ (oddDegree p u * δ r) * get x l u z
    (∀ r l u, η l ≠ 0 → basis.repr (col r l u (-1)) i =
      entry (T (pick i) (pick r)) l u 0 (pick i)) →
    (∀ r l u, entry (T' (pick i) (pick r)) l u 0 (pick i) =
      η l * entry (T (pick i) (pick r)) l u 0 (pick i) +
        if l = 0 ∧ u = 0 then basis.repr (D * basis r) i else 0) →
    (∀ r l u, get (T' (pick i) r) l u 0 ≠ 0 → (oddDegree p u : ZMod 2) =
      δ (pick i) + (δ r : ZMod 2)) →
    (∀ r ∉ Set.range pick, ∀ l u, get (T' (pick i) r) l u 0 = 0) →
    (∀ r ∈ Set.range pick, ∀ l u, get (Ψ r j) l u w ≠ 0 → (oddDegree p u : ZMod 2) = δ r + (δ j : ZMod 2)) →
    (∀ r l u, basis.repr ((v l u).coeff w) r =
      entry (Ψ (pick r) j) l u w (pick r)) →
    basis.repr ((bulkStarFamily Y theta exponent character b deg B cor τ 0
      (divisorLetterFamily η D τ) v (d.val,k) m).coeff w) i =
        entry ((T' * Ψ) (pick i) j) (d.val,k) m w (pick i) := by
  intro get entry hfirst hd hT hoff hΨ hv
  let unit (r : K) (l : Λ × ℤ) (u : J →₀ ℕ) :=
    if l = 0 ∧ u = 0 then Polynomial.C (basis r) else 0
  let star (r : K) (l : Λ × ℤ) (u : J →₀ ℕ) :=
    (bulkStarFamily Y theta exponent character b deg B cor τ 0 (divisorLetterFamily η D τ) (unit r) l u).coeff 0
  have hg := sliceDivisor_star_group Y theta exponent character B cor hIn τ v hfin
    b deg hb (d.val,k) m w η D basis
  have heq (r : K) : unit r = fun l u =>
      @ite _ (l = 0 ∧ u = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (l = 0)) (inferInstanceAs (Decidable (u = 0))))
        (Polynomial.C (basis r)) 0 := by
    funext l u
    by_cases hh : l = 0 ∧ u = 0 <;> simp [unit, hh]
  dsimp only at hg
  simp_rw [← heq] at hg
  rw [hg.2]
  let U : Matrix J J 𝒮(p,e,𝕃) := fun r s => if r ∈ Set.range pick then Ψ r s else 0
  have hprod : (T' * Ψ) (pick i) j = (T' * U) (pick i) j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ Set.range pick
    · simp only [U, ite_eq_left hr]
    have hzero : T' (pick i) r = 0 := by
      apply NovikovSeries.ext
      intro q
      apply SuperMvPowerSeries.ext
      funext u
      apply HahnSeries.ext
      funext t
      apply LaurentPolynomial.ext
      intro z
      rw [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero]
      change ((((T' (pick i) r).coeff q).coeff u).coeff t).coeff z = (0 : ℂ)
      by_cases hz : z = 0
      · subst z
        simpa only [get, dite_eq_left q.property, Subtype.coe_eta] using hoff r hr (q.val,t) u
      exact hloop _ _ _ _ _ _ hz
    rw [hzero,zero_mul,zero_mul]
  rw [hprod]
  have hU : ∀ r l u, get (U r j) l u w ≠ 0 →
      (oddDegree p u : ZMod 2) = δ r + (δ j : ZMod 2) := by
    intro r l u hn
    by_cases hr : r ∈ Set.range pick
    · exact hΨ r hr l u (by simpa only [U, ite_eq_left hr] using hn)
    · exact False.elim (hn (by simp only [U, ite_eq_right hr]; simp [get]))
  have hv' : ∀ r l u, (1 : ℂ) * basis.repr ((v l u).coeff w) r =
      entry (U (pick r) j) l u w (pick r) := by
    intro r l u
    simp only [one_mul, hv, U, ite_eq_left (Set.mem_range_self r (f := pick))]
  have hs : ∀ r l u, u ≤ m → basis.repr (star r l u) i =
      (-1 : ℂ) ^ (0 * (δ (pick r) + 1)) * entry (T' (pick i) (pick r)) l u 0 (pick i) := by
    intro r l u hu
    rw [zero_mul,pow_zero,one_mul,hd]
    have hsq : OddSquarefree p u := oddSquarefree_iff.mpr fun t ht =>
      (Finsupp.le_def.mp hu t).trans (oddSquarefree_iff.mp hm t ht)
    exact sliceDivisor_constant_column Y theta exponent character A τ hcharAdd hexpAdd hexpFibFinite
      hexpMem hAfinite hτsupp hτ00 hparity b deg hb B cor hIn hex hch basis (δ ∘ pick) hδ col hc
      p hp η D hdiv i r l u hsq _ (hfirst r l u)
  have hcvg := slice_target_convolution p DX e theta hp δ pick hinj basis T' U hloop
    i j d m k w hm 0 hT hU hoff (fun _ => 1) (fun l u => (v l u).coeff w) star hv' hs
  dsimp only at hcvg
  simp only [zero_mul,pow_zero,one_mul,mul_one] at hcvg
  exact hcvg hg.1
end HodgeAtoms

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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_constant_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_star_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_target_convolution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
public noncomputable section
open AlgebraicGeometry TauCeti CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- On a fixed target block the bulk star product is the signed action
of the right derivative of the normalized first coefficient. -/
theorem sliceBulk_star_block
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
    (T T' Ψ W : Matrix J J 𝒮(p,e,𝕃)) (a : J)
    (hloop : ∀ i j d m k z, z ≠ 0 → ((((T i j).coeff d).coeff m).coeff k).coeff z = 0)
    (hd : ∀ i j d, (T' i j).coeff d =
      SuperMvPowerSeries.pderiv p (AlgHom.id 𝕃 𝕃) a ((T i j).coeff d))
    (hw : ∀ i j d, (W i j).coeff d = if p a = 1 then
      SuperMvPowerSeries.twist p (AlgHom.id 𝕃 𝕃) ((Ψ i j).coeff d) else (Ψ i j).coeff d)
    (i : K) (j : J) (d : DX) (m : J →₀ ℕ) (k : ℤ) (w : ℕ) (hm : OddSquarefree p m) :
    let get (x : 𝒮(p,e,𝕃)) (l : Λ × ℤ) (u : J →₀ ℕ) (z : ℤ) :=
      if h : l.1 ∈ DX then (((x.coeff ⟨l.1,h⟩).coeff u).coeff l.2).coeff z else 0
    let entry (x : 𝒮(p,e,𝕃)) (l : Λ × ℤ) (u : J →₀ ℕ) (z : ℤ) (r : J) :=
      (-1 : ℂ) ^ (oddDegree p u * δ r) * get x l u z
    (∀ r l u, u ≠ 0 → basis.repr (col r l u (-1)) i =
      entry (T (pick i) (pick r)) l u 0 (pick i)) →
    (∀ r l u, get (T (pick i) r) l u 0 ≠ 0 → (oddDegree p u : ZMod 2) =
      δ (pick i) + (δ r : ZMod 2)) →
    (∀ r ∉ Set.range pick, ∀ l u, get (T (pick i) r) l u 0 = 0) →
    (∀ r ∈ Set.range pick, ∀ l u, get (Ψ r j) l u w ≠ 0 → (oddDegree p u : ZMod 2) = δ r + (δ j : ZMod 2)) →
    (∀ r l u, basis.repr ((v l u).coeff w) r =
      entry (Ψ (pick r) j) l u w (pick r)) →
    basis.repr ((bulkStarTauV Y theta exponent character b deg B cor τ v a (d.val,k) m).coeff w) i =
      (-1 : ℂ) ^ (oddDegree p (Finsupp.single a 1) * (δ j + 1)) *
        entry ((T' * W) (pick i) j) (d.val,k) m w (pick i) := by
  intro get entry hfirst hT hoff hΨ hv
  let ev (k z : ℤ) : 𝕃 →+ ℂ :=
    { toFun := fun x => (x.coeff k).coeff z
      map_zero' := by simp
      map_add' := by intro x y; rw [HahnSeries.coeff_add,AddMonoidAlgebra.coeff_add]; rfl }
  have hshift (r s : J) (l : Λ × ℤ) (u : J →₀ ℕ) (z : ℤ)
      (hz : get (T r s) l (u + Finsupp.single a 1) z = 0) : get (T' r s) l u z = 0 := by
    by_cases hl : l.1 ∈ DX
    · simp only [get, dite_eq_left hl] at hz ⊢
      change ev l.2 z (((T' r s).coeff ⟨l.1,hl⟩).coeff u) = 0
      change ev l.2 z (((T r s).coeff ⟨l.1,hl⟩).coeff (u + Finsupp.single a 1)) = 0 at hz
      rw [hd, SuperMvPowerSeries.coeff_pderiv, ← Nat.cast_add_one, ← nsmul_eq_mul,
        map_nsmul, Units.smul_def, map_zsmul, hz, smul_zero, smul_zero]
    · simp [get,hl]
  have hloop' (r s : J) (q : DX) (u : J →₀ ℕ) (k z : ℤ) (hz : z ≠ 0) :
      ((((T' r s).coeff q).coeff u).coeff k).coeff z = 0 := by
    have he := hshift r s (q.val,k) u z
    simp only [get, dite_eq_left q.property, Subtype.coe_eta] at he
    exact he (hloop _ _ _ _ _ _ hz)
  have htw (r : J) (l : Λ × ℤ) (u : J →₀ ℕ) :
      get (W r j) l u w = (bulkDerivSign theta a u : ℂ) * get (Ψ r j) l u w := by
    simp only [bulkDerivSign_eq_neg_one_pow, hp]
    have hodd : bulkOddExp theta u = oddDegree p u := by
      rw [bulkOddExp_def, oddDegree_apply]
      simp only [hp]
    rw [hodd]
    by_cases hl : l.1 ∈ DX
    · simp only [get, dite_eq_left hl, hw]
      by_cases ha : p a = 1
      · rw [ite_eq_left ha, ite_eq_left ha, SuperMvPowerSeries.coeff_twist]
        change ev l.2 w (((-1 : ℤˣ) ^ oddDegree p u) •
          (((Ψ r j).coeff ⟨l.1,hl⟩).coeff u)) = _
        rw [Units.smul_def, map_zsmul, zsmul_eq_mul, Units.val_pow_eq_pow_val, Int.cast_pow]
        simp [ev]
        rfl
      · simp [ha]
    · simp [get, hl]
  let unit (r : K) (l : Λ × ℤ) (u : J →₀ ℕ) :=
    if l = 0 ∧ u = 0 then Polynomial.C (basis r) else 0
  let star (r : K) (l : Λ × ℤ) (u : J →₀ ℕ) :=
    (bulkStarTauV Y theta exponent character b deg B cor τ (unit r) a l u).coeff 0
  have hg := sliceBulk_star_group Y theta exponent character B cor hIn τ hparity v hfin
    b deg hb (d.val,k) m w a basis
  have heq (r : K) : unit r = fun l u =>
      @ite _ (l = 0 ∧ u = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (l = 0)) (inferInstanceAs (Decidable (u = 0))))
        (Polynomial.C (basis r)) 0 := by
    funext l u
    by_cases hh : l = 0 ∧ u = 0 <;> simp [unit, hh]
  dsimp only at hg
  simp_rw [← heq] at hg
  rw [hg.2]
  let U : Matrix J J 𝒮(p,e,𝕃) := fun r s => if r ∈ Set.range pick then W r s else 0
  have hprod : (T' * W) (pick i) j = (T' * U) (pick i) j := by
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
        simpa only [get, dite_eq_left q.property, Subtype.coe_eta] using
          hshift (pick i) r (q.val,t) u 0 (hoff r hr _ _)
      exact hloop' _ _ _ _ _ _ hz
    rw [hzero,zero_mul,zero_mul]
  rw [hprod]
  refine slice_target_convolution p DX e theta hp δ pick hinj basis T' U hloop'
    i j d m k w hm (oddDegree p (Finsupp.single a 1)) ?_ ?_ ?_
    (fun u => (bulkDerivSign theta a u : ℂ)) (fun l u => (v l u).coeff w) star ?_ ?_ hg.1
  · intro r l u hn
    have hh := hT r l _ (mt (hshift (pick i) r l u 0) hn)
    rw [map_add, Nat.cast_add] at hh
    rw [Nat.cast_add]
    exact (show ∀ x y z t : ZMod 2, x + y = z + t → x = z + (t + y) by decide) _ _ _ _ hh
  · intro r l u hn
    change get (U r j) l u w ≠ 0 at hn
    by_cases hr : r ∈ Set.range pick
    · apply hΨ r hr l u
      intro hz
      apply hn
      simp only [U, ite_eq_left hr, htw, hz, mul_zero]
    · exact False.elim (hn (by simp only [U, ite_eq_right hr]; simp [get]))
  · intro r hr l u
    exact hshift _ _ _ _ _ (hoff r hr _ _)
  · intro r l u
    change _ = entry (U (pick r) j) l u w (pick r)
    simp only [U, ite_eq_left (Set.mem_range_self r (f := pick))]
    rw [hv]
    unfold entry
    rw [htw, mul_left_comm]
  · intro r l u hu
    have hsq : OddSquarefree p u := oddSquarefree_iff.mpr fun t ht =>
      (Finsupp.le_def.mp hu t).trans (oddSquarefree_iff.mp hm t ht)
    exact sliceBulk_constant_column Y theta exponent character A τ hcharAdd hexpAdd hexpFibFinite
      hexpMem hAfinite hτsupp hτ00 hparity b deg hb B cor hIn hex hch basis (δ ∘ pick) hδ col hc
      p hp DX e i r (T (pick i) (pick r)) (T' (pick i) (pick r)) (hfirst r)
      (fun q n k hn => hT (pick r) (q.val,k) n (by simpa [get] using hn))
      a (hd _ _) l u hsq
end HodgeAtoms

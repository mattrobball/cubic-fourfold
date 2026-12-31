module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_polynomial
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Ordinary quantum differential equation after substitution of `τ`, in coordinates: if `out` is
the Fourier solution value of `v` and the coordinates of `v'` are the family `bulkValueFamily` built
from the coordinates of `τ` and `v`, then the left bulk derivative of `out`, shifted by one loop
mode, is the solution value of `v'`. -/
theorem ordinaryFourierSolutionValue_of_valueFamily
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hraw : ∀ l m z, (Function.support (ordinaryFourierSolutionRawTerm theta exponent character
      b deg B cor τ v l m z)).Finite ∧
      out l m z = ∑ᶠ t, ordinaryFourierSolutionRawTerm theta exponent character
        b deg B cor τ v l m z t)
    (a : J) (v' : L × (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv' : ∀ s k o, b.repr ((v' s).coeff k) o =
      bulkValueFamily theta A hAfinite a exponent character (fun i s => b.repr (τ s.1 s.2) i)
        (fun k t s => b.repr ((v s.1 s.2).coeff k) t)
        (fun i t p o => b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
          (b i) (decide (deg i % 2 = 1)) (b t) p.1 p.2) o) k o s) :
    OrdinaryFourierSolutionValue Y theta exponent character τ (fun l m => v' (l, m))
      (fun l m z => fourierLeftBulkCoefficient theta a m •
        out l (m + Finsupp.single a 1) (z - 1)) := by
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  -- the coordinates of the input, of the bulk point and of the quantum product
  let x : Fin N → L × (J →₀ ℕ) → ℂ := fun i s => b.repr (τ s.1 s.2) i
  let w : ℕ → Fin N → L × (J →₀ ℕ) → ℂ := fun k t s => b.repr ((v s.1 s.2).coeff k) t
  let Q : Fin N → Fin N → effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ) → Fin N → ℂ :=
    fun i t p o => b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
      (b i) (decide (deg i % 2 = 1)) (b t) p.1 p.2) o
  let W := bulkValueFamily theta A hAfinite a exponent character x w Q
  have hx : ∀ i s, s ∉ A → x i s = 0 := fun i s hs => by
    show b.repr (τ s.1 s.2) i = 0
    rw [hτsupp s.1 s.2 hs, map_zero, Finsupp.zero_apply]
  have hx0 : ∀ i, x i 0 = 0 := fun i => by
    show b.repr (τ 0 0) i = 0
    rw [hτ00, map_zero, Finsupp.zero_apply]
  have hw : ∀ k t s, s ∉ A → w k t s = 0 := fun k t s hs => by
    show b.repr ((v s.1 s.2).coeff k) t = 0
    rw [hvsupp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  have hwfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0 := fun s =>
    ⟨(v s.1 s.2).natDegree + 1, fun k hk t => by
      show b.repr ((v s.1 s.2).coeff k) t = 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, Finsupp.zero_apply]⟩
  have hv'supp : ∀ l m, (l, m + Finsupp.single a 1) ∉ A → v' (l, m) = 0 := fun l m hlm => by
    refine Polynomial.ext fun k => b.repr.injective (Finsupp.ext fun o => ?_)
    rw [hv', bulkValueFamily_support theta A hAfinite a exponent character x w Q k o (l, m)
      (by rwa [one_smul]), Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  refine ordinaryFourierSolutionValue_of_grouped Y theta exponent character A τ _ _ hexpFibFinite
    hexpMem hAfinite hτsupp hτ00 hparity (Finsupp.single a 1) hv'supp B cor hIn b deg hb (fun l m z hm => ?_)
    fun l m z ⟨j, hj, hlt⟩ => ?_
  swap
  · have h0 : out l (m + Finsupp.single a 1) (z - 1) = 0 := by
      refine (hraw l _ _).2.trans (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
      rw [ordinaryFourierSolutionRawTerm_def]
      exact if_pos (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, hlt.trans_le (Nat.le_add_right _ _)⟩))))
    show _ • out l (m + Finsupp.single a 1) (z - 1) = 0
    rw [h0, smul_zero]
  have hsum := bulkValue_sum theta A hAfinite a exponent character x w Q
    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
    (fun t p n => genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
      (decide (deg t % 2 = 1)) p.1 p.2 n)
    hexpMem hexpAdd hcharAdd hexpFibFinite hx hx0
    (fun i s h => repr_parity Y theta τ hparity b deg hb i s h) hw hwfin
    (fun t d P j => by
      dsimp only
      rw [genusZeroFundamentalSolution_zero, if_neg]
      intro h
      have h1 := DFunLike.congr_fun h.2 j
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
      exact Nat.succ_ne_zero _ h1)
    (fun i t d P n hP => by
      have h1 := bulkQDEOrdinaryTangentExpansion Y b deg hb B cor hIn ω i t d P n fun l hl =>
        hP l ((odd_parityLabel _).mpr (Nat.odd_iff.mpr (of_decide_eq_true hl)))
      refine h1.trans (Finset.sum_congr rfl fun dd _ => Finset.sum_congr rfl fun PP _ => ?_)
      rw [bulkKoszulSign_sort_append, Int.cast_pow, Int.cast_neg, Int.cast_one])
    l m z hm
  have hR : ∀ q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N × (Fin N →₀ ℕ),
      (fun s : L × (J →₀ ℕ) => b.repr ((v' (s.1, s.2)).coeff q.2.1) q.2.2.1) =
        bulkValueFamily theta A hAfinite a exponent character x w Q q.2.1 q.2.2.1 :=
    fun q => funext fun s => hv' s q.2.1 q.2.2.1
  refine Eq.trans ?_ (hsum.trans (finsum_congr fun q => ?_))
  swap
  · rw [hR q]
  show fourierLeftBulkCoefficient theta a m • out l (m + Finsupp.single a 1) (z - 1) = _
  by_cases hC : fourierLeftBulkCoefficient theta a m = 0
  · rw [hC, zero_smul]
    refine (finsum_eq_zero_of_forall_eq_zero fun q => ?_).symm
    rw [Int.cast_zero, zero_mul, mul_zero, zero_smul, ite_self]
  have hm' : ∀ j, Odd (theta j) → (m + Finsupp.single a 1 : J →₀ ℕ) j ≤ 1 := by
    by_contra h
    push Not at h
    exact hC (fourierLeftBulkCoefficient_eq_zero_of_repeated_odd theta a m h)
  rw [ordinaryFourierSolutionValue_grouped Y theta exponent character τ v out A hAfinite hτsupp
    hvsupp B cor b deg hraw l _ (z - 1) hm', ← Int.cast_smul_eq_zsmul ℂ, smul_finsum]
  refine finsum_congr fun q => ?_
  rw [bulkGroupedCoeff_def, smul_ite, smul_zero, smul_smul]
  refine if_congr Iff.rfl (congrArg (· • _) ?_) rfl
  exact mul_left_comm _ _ _

end HodgeAtoms

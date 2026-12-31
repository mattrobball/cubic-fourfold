module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Construction of the `z = 0` divisor quantum-product matrix `MD(τ)` in `Matrix (Fin N) (Fin N) RW`
associated to a parity-preserving bulk point `τ`, a divisor weight `wt`, and an even cohomology
class `ξ`, together with its exact coefficient formula and parity homogeneity. -/
theorem exists_divisorStarMatrix
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (wt : (Λ × ℤ) →+ ℂ)
    (ξ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hξ_even : ∀ q, ξ q ≠ 0 → Even q)
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_par : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hlow_MD : ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          divisorLetterFamily wt ξ τ φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0) →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → False)
    (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    ∃ MD : Matrix (Fin N) (Fin N) RW,
      (∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
        coefW (MD o α) d m k z =
          if z = 0 ∧ OddSquarefree p m then
            sgn m (deg o) *
              ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                  List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
                if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                    (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                  ch s.1 *
                  ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                  b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
                  b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                    (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
                else 0
          else 0) ∧
      (∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
        (((MD o α).coeff d).coeff m) ≠ 0 →
          (oddDegree p m : ZMod 2) = (deg o : ZMod 2) + (deg α : ZMod 2)) := by
  intro RW coefW sgn
  have : IsProjective Y.over.hom := Y.projective
  have : IsProper Y.over.hom := inferInstance
  have : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let C := effectiveNumericalCurveClasses Y.structureMap
  let rawCoeff (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ) : ℂ :=
    if OddSquarefree p m then
      sgn m (deg o) *
        ∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
          if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
              (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
            ch s.1 *
            ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
            b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
            b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
              (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
          else 0
    else 0
  have hraw_low : ∀ o α d m, ∃ low : ℤ, ∀ k < low, rawCoeff o α d m k = 0 := by
    intro o α d m
    obtain ⟨low, hlow⟩ := hlow_MD o α d m
    refine ⟨low, fun k hk => ?_⟩
    dsimp only [rawCoeff]
    by_cases hsq : OddSquarefree p m
    · rw [ite_eq_left hsq]
      suffices (∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
          if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
              (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
            ch s.1 *
            ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
            b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
            b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
              (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
          else 0) = 0 by rw [this, mul_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
      rcases s with ⟨dd, φ, Λ₁, P₁, i₀⟩
      by_cases hc : (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length
      · rw [ite_eq_left hc]
        by_contra hne
        have h1 := left_ne_zero_of_mul hne
        have hφ_ne : divisorLetterFamily wt ξ τ φ.1 φ.2 ≠ 0 := by
          intro h0
          apply right_ne_zero_of_mul h1
          rw [h0, map_zero, Finsupp.zero_apply]
        have hΛ_ne : ∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0 := by
          have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
          intro y hy h0
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
          have hlj : j < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hc.2, min_self]; exact hj
          have hmem : (Λ₁[j]'hj, (P₁.toMultiset.sort (· ≤ ·))[j]'(hc.2.symm ▸ hj)) ∈
              Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[j]'hlj =
                (Λ₁[j]'hj, (P₁.toMultiset.sort (· ≤ ·))[j]'(hc.2.symm ▸ hj)) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hlj
          apply hprod
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
          rw [h0, map_zero, Finsupp.zero_apply]
        have hb_ne := right_ne_zero_of_mul hne
        exact hlow k hk dd φ Λ₁ P₁ i₀ hc.1 hc.2 hφ_ne hΛ_ne hb_ne
      · exact ite_eq_right hc
    · exact ite_eq_right hsq
  let laurentEntry (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) : A∞ :=
    { coeff := fun k => LaurentPolynomial.C (rawCoeff o α d m k)
      isPWO_support' := by
        obtain ⟨low, hlow⟩ := hraw_low o α d m
        have hbdd : BddBelow (Function.support fun k => LaurentPolynomial.C (rawCoeff o α d m k)) := by
          refine ⟨low, fun k hk => ?_⟩
          rw [Function.mem_support] at hk
          by_contra hlt
          push Not at hlt
          exact hk (by rw [hlow k hlt, map_zero])
        exact hbdd.isWF.isPWO }
  let MD : Matrix (Fin N) (Fin N) RW := fun o α =>
    { coeff := fun d =>
        ⟨fun m => laurentEntry o α d m, fun hnsq => by
          refine HahnSeries.ext (funext fun k => ?_)
          change LaurentPolynomial.C (rawCoeff o α d _ k) = 0
          dsimp only [rawCoeff]
          rw [ite_eq_right hnsq, map_zero]⟩
      finite_lt := fun c => (hfin_eW c).subset fun d hd => hd.2 }
  have hMD_coef : ∀ o α d m k z,
      coefW (MD o α) d m k z =
        if z = 0 ∧ OddSquarefree p m then
          sgn m (deg o) *
            ∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0 := by
    intro o α d m k z
    change (LaurentPolynomial.C (rawCoeff o α d m k)).coeff z = _
    rw [LaurentPolynomial.C_apply]
    dsimp only [rawCoeff]
    by_cases hz : z = 0
    · by_cases hsq : OddSquarefree p m
      · rw [ite_eq_left hz, ite_eq_left hsq, ite_eq_left ⟨hz, hsq⟩]
      · rw [ite_eq_left hz, ite_eq_right hsq, ite_eq_right (fun h => hsq h.2)]
    · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.1)]
  refine ⟨MD, hMD_coef, ?_⟩
  intro o α d m hne
  have hex_k : ∃ k : ℤ, rawCoeff o α d m k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine HahnSeries.ext (funext fun k => ?_)
    change LaurentPolynomial.C (rawCoeff o α d m k) = 0
    rw [hall k, map_zero]
  obtain ⟨k, hk⟩ := hex_k
  dsimp only [rawCoeff] at hk
  have hsq : OddSquarefree p m := by by_contra h; exact hk (ite_eq_right h)
  rw [ite_eq_left hsq] at hk
  have hsum_ne := right_ne_zero_of_mul hk
  have hex_s : ∃ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
      (if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
          (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
        ch s.1 *
        ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
        ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
        b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
        b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
      else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (finsum_eq_zero_of_forall_eq_zero hall)
  obtain ⟨⟨dd, φ, Λ₁, P₁, i₀⟩, hs_ne⟩ := hex_s
  have hc : (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) ∧
      (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length := by
    by_contra hc; exact hs_ne (ite_eq_right hc)
  rw [ite_eq_left hc] at hs_ne
  have hrep_Q : b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
      (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 := right_ne_zero_of_mul hs_ne
  have hleft := left_ne_zero_of_mul hs_ne
  have hrep_φ : b.repr (divisorLetterFamily wt ξ τ φ.1 φ.2) i₀ ≠ 0 := right_ne_zero_of_mul hleft
  have hprod_Λ : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map
      fun r => b.repr (τ r.1.1 r.1.2) r.2).prod ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hleft)
  have hodd_eq : ∀ u : K →₀ ℕ, oddDegree p u = bulkOddExp degK u := fun u => by
    rw [oddDegree_apply, bulkOddExp_def]
    refine Finsupp.sum_congr fun i _ => ?_
    by_cases h : p i = 1
    · rw [ite_eq_left h, ite_eq_left ((hp i).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun ho => h ((hp i).mp ho))]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hdiv_par : ∀ l' u q, (divisorLetterFamily wt ξ τ l' u) q ≠ 0 →
      (Odd q ↔ Odd (u.sum fun i e => (e : ℤ) * degK i)) := by
    intro l' u q hq
    rw [divisorLetterFamily_def, DirectSum.add_apply, DirectSum.smul_apply] at hq
    by_cases h1 : (τ l' u) q ≠ 0
    · exact hτ_par l' u q h1
    · push Not at h1
      rw [h1, smul_zero, zero_add] at hq
      have h0 : (l', u) = 0 := by by_contra hne'; exact hq (by rw [ite_eq_right hne']; rfl)
      rw [ite_eq_left h0] at hq
      have hu0 : u = 0 := congrArg Prod.snd h0
      have hev : Even q := hξ_even q hq
      rw [hu0, Finsupp.sum_zero_index]
      exact ⟨fun ho => absurd hev (Nat.not_even_iff_odd.mpr ho), fun ho => absurd ho (by decide)⟩
  have hpar_zmod : ∀ (l' : Λ × ℤ) (u : K →₀ ℕ) (r : Fin N),
      b.repr (τ l' u) r ≠ 0 → (deg r : ZMod 2) = (oddDegree p u : ZMod 2) := by
    intro l' u r hr
    have hcomp := bulkRepr_ne_zero_component_ne_zero Y b deg hb _ _ hr
    have hiff := (hτ_par l' u (deg r) hcomp).trans (bulkOddExp_parity degK u)
    rw [← hodd_eq u] at hiff
    rcases hz2 (deg r : ZMod 2) with h0 | h1
    · rw [h0]
      rcases hz2 (oddDegree p u : ZMod 2) with h0' | h1'
      · exact h0'.symm
      · exfalso
        have ho : Odd (deg r) := hiff.mpr (ZMod.natCast_eq_one_iff_odd.mp h1')
        exact zero_ne_one (h0.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho))
    · rw [h1]
      exact (ZMod.natCast_eq_one_iff_odd.mpr (hiff.mp (ZMod.natCast_eq_one_iff_odd.mp h1))).symm
  have hdeg_i0 : (deg i₀ : ZMod 2) = (oddDegree p φ.2 : ZMod 2) := by
    have hcomp := bulkRepr_ne_zero_component_ne_zero Y b deg hb _ _ hrep_φ
    have hiff := (hdiv_par φ.1 φ.2 (deg i₀) hcomp).trans (bulkOddExp_parity degK φ.2)
    rw [← hodd_eq φ.2] at hiff
    rcases hz2 (deg i₀ : ZMod 2) with h0 | h1
    · rw [h0]
      rcases hz2 (oddDegree p φ.2 : ZMod 2) with h0' | h1'
      · exact h0'.symm
      · exfalso
        have ho : Odd (deg i₀) := hiff.mpr (ZMod.natCast_eq_one_iff_odd.mp h1')
        exact zero_ne_one (h0.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho))
    · rw [h1]
      exact (ZMod.natCast_eq_one_iff_odd.mpr (hiff.mp (ZMod.natCast_eq_one_iff_odd.mp h1))).symm
  have hdeg_P1 : ((P₁.sum fun r e => (e : ℤ) * ((deg r : ℤ) - 2) : ℤ) : ZMod 2) =
      (oddDegree p Λ₁.sum.2 : ZMod 2) := by
    have h1 : ((P₁.sum fun r e => (e : ℤ) * ((deg r : ℤ) - 2) : ℤ) : ZMod 2) =
        ((P₁.toMultiset.sort (· ≤ ·)).map fun r => (deg r : ZMod 2)).sum := by
      have hcast : ((P₁.sum fun r e => (e : ℤ) * ((deg r : ℤ) - 2) : ℤ) : ZMod 2) =
          P₁.sum fun r e => (e : ZMod 2) * (deg r : ZMod 2) := by
        simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [h2z, sub_zero]
      rw [hcast]
      have hms : ((P₁.toMultiset.sort (· ≤ ·)).map fun r => (deg r : ZMod 2)).sum =
          (P₁.toMultiset.map fun r => (deg r : ZMod 2)).sum := by
        rw [← Multiset.sort_eq P₁.toMultiset (· ≤ ·), Multiset.map_coe]; simp
      rw [hms]
      have hsum_ms : ∀ Q : Fin N →₀ ℕ,
          Q.sum (fun r e => (e : ZMod 2) * (deg r : ZMod 2)) =
            (Q.toMultiset.map fun r => (deg r : ZMod 2)).sum := by
        intro Q
        induction Q using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ =>
          rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add,
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring), ih₁, ih₂]
        | single r e =>
          rw [Finsupp.toMultiset_single, Finsupp.sum_single_index (by simp),
            Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
            nsmul_eq_mul]
      exact hsum_ms P₁
    rw [h1, hodd_eq, bulkOddExp_sum_cast]
    have hlen' : Λ₁.length = (P₁.toMultiset.sort (· ≤ ·)).length := hc.2.symm
    have hlist : ((P₁.toMultiset.sort (· ≤ ·)).map fun r => (deg r : ZMod 2)) =
        Λ₁.map fun y => ((bulkOddExp degK y.2 : ℕ) : ZMod 2) := by
      refine List.ext_getElem (by simp [hc.2]) fun j h1' h2' => ?_
      simp only [List.getElem_map]
      have hj : j < Λ₁.length := by simpa using h2'
      have hlj : j < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
        rw [List.length_zip, hc.2, min_self]; exact hj
      have hmem : (Λ₁[j]'hj, (P₁.toMultiset.sort (· ≤ ·))[j]'(hlen' ▸ hj)) ∈
          Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
        have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[j]'hlj =
            (Λ₁[j]'hj, (P₁.toMultiset.sort (· ≤ ·))[j]'(hlen' ▸ hj)) := List.getElem_zip
        rw [← hget]; exact List.getElem_mem hlj
      have hrne : b.repr (τ (Λ₁[j]'hj).1 (Λ₁[j]'hj).2)
          ((P₁.toMultiset.sort (· ≤ ·))[j]'(hlen' ▸ hj)) ≠ 0 := by
        intro h0; exact hprod_Λ (List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, h0⟩))
      rw [← hodd_eq]
      exact hpar_zmod _ _ _ hrne
    rw [hlist]
  have hwt := bulkProdOrd_weight Y b deg hb B cor hIn i₀ α dd P₁ o hrep_Q
  have hwt2 := congrArg (fun z : ℤ => (z : ZMod 2)) hwt
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [Int.cast_add, Int.cast_mul, h2z, zero_mul, add_zero, Int.cast_add, Int.cast_add,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, hdeg_i0, hdeg_P1] at hwt2
  have hm_sum : m = φ.2 + Λ₁.sum.2 := by
    have := congrArg Prod.snd hc.1; simpa using this.symm
  have hodd_m : (oddDegree p m : ZMod 2) = (oddDegree p φ.2 : ZMod 2) + (oddDegree p Λ₁.sum.2 : ZMod 2) := by
    rw [hm_sum, hodd_eq, hodd_eq, hodd_eq, bulkOddExp_add, Nat.cast_add]
  have hsolve : ∀ x y w : ZMod 2, y = x + w → x = y + w := by decide
  have hwt2' : (deg o : ZMod 2) = (oddDegree p m : ZMod 2) + (deg α : ZMod 2) := by
    rw [hwt2, hodd_m]; ring
  exact hsolve _ _ _ hwt2'

/-- Matrix representation of `divisorVPrime`: for a family `v` represented by a nonnegative-`z`
matrix `V_mat`, the `(o, j)` entry of `E_mat V_mat + MD * V_mat` at `(d, m, k, n)` equals
`sgn m (deg o)` times the `o`-th basis coordinate of `(divisorVPrime ... τ (v j) (d, k) m).coeff n`,
and vanishes for `z < 0`. -/
theorem divisorVPrime_eq_matrix_deriv_add_mul
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (wt : (Λ × ℤ) →+ ℂ) (curveWt : Wdeg →+ ℂ)
    (hcurveWt : ∀ (d : Wdeg) (k : ℤ), wt (d.val, k) = curveWt d)
    (ξ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hξ_even : ∀ q, ξ q ≠ 0 → Even q)
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_supp : ∀ l m, l.1 ∉ Wdeg → τ l m = 0)
    (hτ_par : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (MD : Matrix (Fin N) (Fin N) (𝒮(p, eW, A∞)))
    (hMD_coef : ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((MD o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                b.repr (divisorLetterFamily wt ξ τ s.2.1.1 s.2.1.2) s.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0)
    (v : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv_supp : ∀ j l m, l.1 ∉ Wdeg → v j l m = 0)
    (V_mat : Matrix (Fin N) K (𝒮(p, eW, A∞)))
    (hV_coef : ∀ (α : Fin N) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat α j).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * deg α)) *
            b.repr ((v j (d.val, k) ν).coeff z.toNat) α
        else 0)
    (hfin_v : ∀ (j : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v j s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξ τ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    let zS : A∞ := HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1)
    let coeffEmb : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let DcurveWt := eulerWeightOp p eW coeffEmb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
    let E_mat (U : Matrix (Fin N) K RW) : Matrix (Fin N) K RW :=
      fun o j => zS • DcurveWt (U o j)
    (∀ o j d m k (z : ℤ), z < 0 → coefW ((E_mat V_mat + MD * V_mat) o j) d m k z = 0) ∧
    (∀ o j d m k (n : ℕ),
      coefW ((E_mat V_mat + MD * V_mat) o j) d m k (n : ℤ) =
        sgn m (deg o) *
          b.repr ((divisorVPrime Y degK ex ch b deg B cor wt ξ τ (v j) (d.val, k) m).coeff n) o) := by
  intro RW coefW sgn zS coeffEmb DcurveWt E_mat
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let C := effectiveNumericalCurveClasses Y.structureMap
  have hsq_iff : ∀ u : K →₀ ℕ, OddSquarefree p u ↔ ∀ i, Odd (degK i) → u i ≤ 1 := fun u => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  have hodd_eq : ∀ u : K →₀ ℕ, oddDegree p u = bulkOddExp degK u := fun u => by
    rw [oddDegree_apply, bulkOddExp_def]
    refine Finsupp.sum_congr fun i _ => ?_
    by_cases h : p i = 1
    · rw [ite_eq_left h, ite_eq_left ((hp i).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun ho => h ((hp i).mp ho))]
  have hkoszul_eq : ∀ u v' : K →₀ ℕ, koszulExponent p u v' = bulkCrossExp degK u v' := fun u v' => by
    rw [koszulExponent_apply, bulkCrossExp_def]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    by_cases h1 : j < i ∧ p i = 1 ∧ p j = 1
    · have h2 : Odd (degK i) ∧ Odd (degK j) ∧ j < i := ⟨(hp i).mpr h1.2.1, (hp j).mpr h1.2.2, h1.1⟩
      rw [ite_eq_left h1, ite_eq_left h2, mul_comm]
    · have h2 : ¬ (Odd (degK i) ∧ Odd (degK j) ∧ j < i) := fun h =>
        h1 ⟨h.2.2, (hp i).mp h.1, (hp j).mp h.2.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  have hdiv_supp : ∀ l m, l.1 ∉ Wdeg → divisorLetterFamily wt ξ τ l m = 0 := by
    intro l m hl
    rw [divisorLetterFamily_def, hτ_supp l m hl, smul_zero, zero_add]
    have hne : (l, m) ≠ 0 := fun h0 => hl (by
      have hl0 : l = 0 := congrArg Prod.fst h0
      rw [hl0]; exact Wdeg.zero_mem)
    rw [ite_eq_right hne]
  have hdiv_par : ∀ l' u q, (divisorLetterFamily wt ξ τ l' u) q ≠ 0 →
      (Odd q ↔ Odd (u.sum fun i e => (e : ℤ) * degK i)) := by
    intro l' u q hq
    rw [divisorLetterFamily_def, DirectSum.add_apply, DirectSum.smul_apply] at hq
    by_cases h1 : (τ l' u) q ≠ 0
    · exact hτ_par l' u q h1
    · push Not at h1
      rw [h1, smul_zero, zero_add] at hq
      have h0 : (l', u) = 0 := by by_contra hne'; exact hq (by rw [ite_eq_right hne']; rfl)
      rw [ite_eq_left h0] at hq
      have hu0 : u = 0 := congrArg Prod.snd h0
      have hev : Even q := hξ_even q hq
      rw [hu0, Finsupp.sum_zero_index]
      exact ⟨fun ho => absurd hev (Nat.not_even_iff_odd.mpr ho), fun ho => absurd ho (by decide)⟩
  have hcoefW_zS : ∀ (x : RW) d m k (z : ℤ),
      coefW (zS • x) d m k z = coefW x d m k (z - 1) := by
    intro x d m k z
    dsimp only [coefW, zS]
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
    change ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) * ((x.coeff d).coeff m)).coeff k).coeff z = _
    rw [HahnSeries.coeff_single_zero_mul]
    change (LaurentPolynomial.T 1 * (((x.coeff d).coeff m).coeff k)).coeff z = _
    rw [mul_comm, LaurentPolynomial.coeff_mul_T]
  have hcoefW_Dcurve : ∀ (x : RW) d m k z,
      coefW (DcurveWt x) d m k z = curveWt d * coefW x d m k z := by
    intro x d m k z
    dsimp only [coefW, DcurveWt]
    rw [eulerWeightOp_coeff]
    change (((HahnSeries.C (LaurentPolynomial.C (curveWt d)) * ((x.coeff d).coeff m)).coeff k).coeff z) = _
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, LaurentPolynomial.coeff_C_mul]
  have hcoefW_mul_z0 : ∀ (X Y' : RW)
      (_ : ∀ d m k z, z ≠ 0 → coefW X d m k z = 0)
      (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      coefW (X * Y') d m k z =
        if OddSquarefree p m then
          ∑ dd ∈ (finite_add_eq_of_energy hpos hfin_eW d).toFinset,
            ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
              (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
                ∑ kk ∈ Finset.antidiagonal (((X.coeff dd.1).coeff mm.1).isPWO_support)
                    (((Y'.coeff dd.2).coeff mm.2).isPWO_support) k,
                  coefW X dd.1 mm.1 kk.1 0 * coefW Y' dd.2 mm.2 kk.2 z
        else 0 := by
    intro X Y' hXz0 d m k z
    by_cases hsq : OddSquarefree p m
    · rw [ite_eq_left hsq]
      let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
      dsimp only [coefW]
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
          (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
          (fun u v huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun dd _ => ?_
      rw [superCoeff_mul (X.coeff dd.1) (Y'.coeff dd.2) hsq, HahnSeries.coeff_sum,
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun mm _ => ?_
      have hu_c : ∀ (u : ℤˣ) (s : A∞), ((u • s).coeff k).coeff z = ((u : ℤ) : ℂ) * (s.coeff k).coeff z := by
        intro u s
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]
      rw [hu_c, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun kk _ => ?_
      have hXeq : (((X.coeff dd.1).coeff mm.1).coeff kk.1) =
          LaurentPolynomial.C (coefW X dd.1 mm.1 kk.1 0) := by
        apply LaurentPolynomial.ext; intro z'
        rw [LaurentPolynomial.C_apply]
        by_cases hz' : z' = 0
        · subst hz'; rw [ite_eq_left rfl]
        · rw [ite_eq_right hz']; exact hXz0 dd.1 mm.1 kk.1 z' hz'
      conv_lhs => rw [hXeq, LaurentPolynomial.coeff_C_mul]
    · rw [ite_eq_right hsq]
      dsimp only [coefW]
      rw [((X * Y').coeff d).coeff_eq_zero_of_not_oddSquarefree hsq, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hEmat_neg : ∀ o j d m k (z : ℤ), z < 0 → coefW (E_mat V_mat o j) d m k z = 0 := by
    intro o j d m k z hz
    dsimp only [E_mat]
    rw [hcoefW_zS, hcoefW_Dcurve]; dsimp only [coefW]
    rw [hV_coef, ite_eq_right (c := 0 ≤ z - 1 ∧ OddSquarefree p m) (fun h => by have := h.1; omega), mul_zero]
  have hEmat_nat : ∀ o j d m k (n : ℕ),
      coefW (E_mat V_mat o j) d m k (n : ℤ) =
        if OddSquarefree p m then
          sgn m (deg o) * b.repr ((Polynomial.X * (wt (d.val, k) • v j (d.val, k) m)).coeff n) o
        else 0 := by
    intro o j d m k n
    by_cases hsq : OddSquarefree p m
    · rw [ite_eq_left hsq]
      cases n with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, map_zero, Finsupp.zero_apply, mul_zero]
        dsimp only [E_mat]
        rw [hcoefW_zS, hcoefW_Dcurve]; dsimp only [coefW]
        rw [hV_coef, ite_eq_right (c := 0 ≤ ((0 : ℕ) : ℤ) - 1 ∧ OddSquarefree p m) (fun h => by have := h.1; omega), mul_zero]
      | succ n =>
        rw [Polynomial.coeff_X_mul,
          show (wt (d.val, k) • v j (d.val, k) m).coeff n = wt (d.val, k) • (v j (d.val, k) m).coeff n from rfl,
          map_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [E_mat]
        rw [hcoefW_zS, hcoefW_Dcurve]; dsimp only [coefW]; rw [hV_coef]
        have hsub1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        rw [hsub1, Int.toNat_natCast, ite_eq_left ⟨Int.natCast_nonneg n, hsq⟩, hcurveWt d k]
        ring
    · rw [ite_eq_right hsq]
      dsimp only [E_mat]
      rw [hcoefW_zS, hcoefW_Dcurve]; dsimp only [coefW]
      rw [hV_coef, ite_eq_right (fun h => hsq h.2), mul_zero]
  have hMV_neg : ∀ o j d m k (z : ℤ), z < 0 → coefW ((MD * V_mat) o j) d m k z = 0 := by
    intro o j d m k z hz
    change coefW (∑ α : Fin N, MD o α * V_mat α j) d m k z = 0
    have hsum_c : coefW (∑ α : Fin N, MD o α * V_mat α j) d m k z =
        ∑ α : Fin N, coefW (MD o α * V_mat α j) d m k z := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_c]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [hcoefW_mul_z0 (MD o α) (V_mat α j)
      (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hMD_coef, ite_eq_right (fun h => hz' h.1)])]
    split_ifs with hsq
    · refine Finset.sum_eq_zero fun dd _ => Finset.sum_eq_zero fun mm _ => ?_
      suffices (∑ kk ∈ Finset.antidiagonal (((MD o α).coeff dd.1).coeff mm.1).isPWO_support
          (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
          coefW (MD o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 z) = 0 by
        rw [this, mul_zero]
      refine Finset.sum_eq_zero fun kk _ => ?_
      dsimp only [coefW]; rw [hV_coef, ite_eq_right (fun h => by have := h.1; omega), mul_zero]
    · rfl
  refine ⟨fun o j d m k z hz => ?_, fun o j d m k n => ?_⟩
  · have hadd : coefW ((E_mat V_mat + MD * V_mat) o j) d m k z =
        coefW (E_mat V_mat o j) d m k z + coefW ((MD * V_mat) o j) d m k z := by
      dsimp only [coefW]
      rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, hEmat_neg o j d m k z hz, hMV_neg o j d m k z hz, add_zero]
  · have hadd : coefW ((E_mat V_mat + MD * V_mat) o j) d m k (n : ℤ) =
        coefW (E_mat V_mat o j) d m k (n : ℤ) + coefW ((MD * V_mat) o j) d m k (n : ℤ) := by
      dsimp only [coefW]
      rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, hEmat_nat]
    by_cases hsq : OddSquarefree p m
    swap
    · rw [ite_eq_right hsq, zero_add]
      have hrep : ∃ i, Odd (degK i) ∧ 1 < m i := by
        have hnot : ¬ ∀ i, Odd (degK i) → m i ≤ 1 := fun h => hsq ((hsq_iff m).mpr h)
        push Not at hnot; exact hnot
      rw [divisorVPrime_of_repeated Y degK ex ch b deg B cor wt ξ τ (v j) (d.val, k) m hrep,
        Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]
      change coefW (∑ α : Fin N, MD o α * V_mat α j) d m k (n : ℤ) = 0
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [((MD o α * V_mat α j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [ite_eq_left hsq]
    have hnotrep : ¬ ∃ i, Odd (degK i) ∧ 1 < m i := by
      rintro ⟨i, hi, hlt⟩; have := (hsq_iff m).mp hsq i hi; omega
    rw [divisorVPrime_of_not_repeated Y degK ex ch b deg B cor wt ξ τ (v j) (d.val, k) m hnotrep,
      Polynomial.coeff_add, map_add, Finsupp.add_apply, mul_add]
    congr 1
    let SType := C × ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) ×
      List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ
    let ZType := C × ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) ×
      List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N
    let MType := C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N
    let Pset (len : ℕ) : Finset (Fin N →₀ ℕ) :=
      (Finset.univ.finsupp fun _ : Fin N => Finset.range (len + 1)).filter
        (fun P₁ => (P₁.toMultiset.sort (· ≤ ·)).length = len)
    have hPset_mem : ∀ (len : ℕ) (P₁ : Fin N →₀ ℕ),
        P₁ ∈ Pset len ↔ (P₁.toMultiset.sort (· ≤ ·)).length = len := by
      intro len P₁
      rw [Finset.mem_filter, Finset.mem_finsupp_iff]
      refine ⟨fun h => h.2, fun h => ⟨⟨fun _ _ => Finset.mem_univ _, fun t _ => ?_⟩, h⟩⟩
      rw [Finset.mem_range]
      have hle : P₁ t ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
        have hcnt : P₁ t = (P₁.toMultiset.sort (· ≤ ·)).count t := by
          rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
        rw [hcnt]; exact List.count_le_length
      omega
    let Gterm : ZType × Fin N → ℂ := fun zα =>
      let z := zα.1; let α := zα.2
      if (ex z.1, 0) + z.2.1 + z.2.2.1 + z.2.2.2.1.sum = ((d.val, k), m) ∧
          (z.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = z.2.2.2.1.length then
        sgn m (deg o) * (ch z.1 * bulkStarFamilySign degK 0 deg z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 *
          ((z.2.2.2.1.zip (z.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
            fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
          b.repr (divisorLetterFamily wt ξ τ z.2.2.1.1 z.2.2.1.2) z.2.2.2.2.2 *
          b.repr ((v j z.2.1.1 z.2.1.2).coeff n) α *
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b z.2.2.2.2.2) (decide (deg z.2.2.2.2.2 % 2 = 1)) (b α) z.1 z.2.2.2.2.1) o)
      else 0
    have hGfin : (Function.support Gterm).Finite := by
      have hsub : Function.support Gterm ⊆
          ⋃ b0 ∈ (hfin_v j (d.val, k) m).toFinset,
            (fun r : (Fin N →₀ ℕ) × Fin N × Fin N =>
              ((b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, r.1, r.2.1), r.2.2)) ''
              ((Pset b0.2.2.2.length : Set (Fin N →₀ ℕ)) ×ˢ Set.univ) := by
        rintro ⟨⟨dd, ψ, φ, Λ₁, P₁, i₀⟩, α⟩ hne
        rw [Function.mem_support] at hne
        dsimp only [Gterm] at hne
        have hc : (ex dd, 0) + ψ + φ + Λ₁.sum = ((d.val, k), m) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length := by
          by_contra hc; exact hne (ite_eq_right hc)
        rw [ite_eq_left hc] at hne
        have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
        have hvco := right_ne_zero_of_mul h1
        have hvne : v j ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
        have h2 := left_ne_zero_of_mul h1
        have hφne : divisorLetterFamily wt ξ τ φ.1 φ.2 ≠ 0 := fun h0 =>
          right_ne_zero_of_mul h2 (by rw [h0, map_zero, Finsupp.zero_apply])
        have hΛne : ∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0 := by
          have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
          intro y hy h0
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
          have hli : idx < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hc.2, min_self]; exact hidx
          have hmem : (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
              Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hli
          apply hprod
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
          rw [h0, map_zero, Finsupp.zero_apply]
        have hb0 : (dd, ψ, φ, Λ₁) ∈ (hfin_v j (d.val, k) m).toFinset :=
          (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hφne, hΛne⟩
        exact Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ₁), hb0, (P₁, i₀, α),
          ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _⟩, rfl⟩
      exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
        (((Finset.finite_toSet _).prod Set.finite_univ).image _)).subset hsub
    have hRHS_G : sgn m (deg o) *
        b.repr ((bulkStarFamily Y degK ex ch b deg B cor τ 0
          (divisorLetterFamily wt ξ τ) (v j) (d.val, k) m).coeff n) o =
        ∑ᶠ zα : ZType × Fin N, Gterm zα := by
      let Fpoly : SType → Polynomial HC := fun s =>
        if (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = ((d.val, k), m) ∧
            (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
          (ch s.1 * bulkStarFamilySign degK 0 deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
            ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => (b.repr (τ r.1.1 r.1.2)) r.2).prod *
            (b.repr (divisorLetterFamily wt ξ τ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
            Polynomial.monomial s.2.2.2.2.2.2
              (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
                ((v j s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
        else 0
      have hFfin : (Function.support Fpoly).Finite := by
        obtain ⟨Kdeg, hKdeg⟩ := ((hfin_v j (d.val, k) m).image fun b0 => (v j b0.2.1.1 b0.2.1.2).natDegree).bddAbove
        have hsub : Function.support Fpoly ⊆
            ⋃ b0 ∈ (hfin_v j (d.val, k) m).toFinset,
              (fun r : (Fin N →₀ ℕ) × Fin N × ℕ =>
                (b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, r.1, r.2.1, r.2.2)) ''
                ((Pset b0.2.2.2.length : Set (Fin N →₀ ℕ)) ×ˢ (Set.univ ×ˢ Set.Iic Kdeg)) := by
          rintro ⟨dd, ψ, φ, Λ₁, P₁, i₀, k'⟩ hs
          rw [Function.mem_support] at hs
          dsimp only [Fpoly] at hs
          have hc : (ex dd, 0) + ψ + φ + Λ₁.sum = ((d.val, k), m) ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length := by
            by_contra hc; exact hs (ite_eq_right hc)
          rw [ite_eq_left hc] at hs
          have hsc := left_ne_zero_of_smul hs
          have hmo := right_ne_zero_of_smul hs
          have hvco : (v j ψ.1 ψ.2).coeff k' ≠ 0 := fun h0 => hmo (by
            rw [h0, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, map_zero])
          have hvne : v j ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero])
          have hφne : divisorLetterFamily wt ξ τ φ.1 φ.2 ≠ 0 := fun h0 =>
            right_ne_zero_of_mul hsc (by rw [h0, map_zero, Finsupp.zero_apply])
          have hΛne : ∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0 := by
            have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul hsc)
            intro y hy h0
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
            have hli : idx < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
              rw [List.length_zip, hc.2, min_self]; exact hidx
            have hmem : (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
                Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
              have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                  (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
              rw [← hget]; exact List.getElem_mem hli
            apply hprod
            refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
            rw [h0, map_zero, Finsupp.zero_apply]
          have hb0 : (dd, ψ, φ, Λ₁) ∈ (hfin_v j (d.val, k) m).toFinset :=
            (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hφne, hΛne⟩
          exact Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ₁), hb0, (P₁, i₀, k'),
            ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _,
              (Polynomial.le_natDegree_of_ne_zero hvco).trans
                (hKdeg (Set.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mp hb0)))⟩, rfl⟩
        exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
          (((Finset.finite_toSet _).prod (Set.finite_univ.prod (Set.finite_Iic Kdeg))).image _)).subset hsub
      let Φ : Polynomial HC →+ ℂ :=
        (Finsupp.applyAddHom o).comp (b.repr.toLinearMap.toAddMonoidHom.comp
          (Polynomial.lcoeff HC n).toAddMonoidHom)
      have hΦ : ∀ q : Polynomial HC, Φ q = b.repr (q.coeff n) o := fun _ => rfl
      rw [← hΦ, show bulkStarFamily Y degK ex ch b deg B cor τ 0
          (divisorLetterFamily wt ξ τ) (v j) (d.val, k) m = ∑ᶠ s, Fpoly s from by
        rw [bulkStarFamily_def]; refine finsum_congr fun s => ?_; dsimp only [Fpoly]; convert rfl]
      rw [Φ.map_finsum hFfin, ← smul_eq_mul, smul_finsum]
      let ιZ : ZType → SType := fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, n)
      have hιZ : Function.Injective ιZ := by
        rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
        simp only [ιZ] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl
      rw [finsum_eq_finsum_comp_of_support ιZ hιZ _ ?_, finsum_curry Gterm hGfin]
      · refine finsum_congr fun z => ?_
        rw [finsum_eq_sum_of_fintype]
        obtain ⟨dd, ψ, φ, Λ₁, P₁, i₀⟩ := z
        dsimp only [ιZ, Fpoly, Gterm]
        by_cases hc : (ex dd, 0) + ψ + φ + Λ₁.sum = ((d.val, k), m) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length
        · rw [ite_eq_left hc, hΦ, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial,
            Finsupp.single_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
            bulkProdOrd_right_sum Y B cor hIn b _ (b i₀) _ ((v j ψ.1 ψ.2).coeff n) dd P₁,
            map_sum, Finsupp.finsetSum_apply, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [ite_eq_left hc, map_smul, Finsupp.smul_apply, smul_eq_mul]
          ring
        · rw [ite_eq_right hc, map_zero, smul_zero]
          exact (Finset.sum_eq_zero fun α _ => ite_eq_right hc).symm
      · rintro ⟨dd, ψ, φ, Λ₁, P₁, i₀, k'⟩ hne
        have hk' : k' = n := by
          by_contra hk'
          apply hne
          dsimp only [Fpoly]
          by_cases hc : (ex dd, 0) + ψ + φ + Λ₁.sum = ((d.val, k), m) ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length
          · rw [ite_eq_left hc, hΦ, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial,
              Finsupp.single_eq_of_ne (Ne.symm hk'), smul_zero, map_zero, Finsupp.zero_apply,
              smul_zero]
          · rw [ite_eq_right hc, map_zero, smul_zero]
        exact ⟨(dd, ψ, φ, Λ₁, P₁, i₀), by dsimp only [ιZ]; rw [hk']⟩
    rw [hRHS_G]
    change coefW (∑ α : Fin N, MD o α * V_mat α j) d m k (n : ℤ) = _
    have hsum_c : coefW (∑ α : Fin N, MD o α * V_mat α j) d m k (n : ℤ) =
        ∑ α : Fin N, coefW (MD o α * V_mat α j) d m k (n : ℤ) := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_c]
    rw [finsum_curry Gterm hGfin]
    have hswap_G : (∑ᶠ z : ZType, ∑ᶠ α : Fin N, Gterm (z, α)) =
        ∑ α : Fin N, ∑ᶠ z : ZType, Gterm (z, α) := by
      have hswap1 := finsum_curry (fun p : Fin N × ZType => Gterm (p.2, p.1))
        (by
          let e : ZType × Fin N ≃ Fin N × ZType := Equiv.prodComm ZType (Fin N)
          exact (hGfin.image e).subset fun p hp => ⟨(p.2, p.1), hp, rfl⟩)
      rw [← finsum_eq_sum_of_fintype, ← hswap1, ← finsum_curry Gterm hGfin]
      exact (finsum_comp_equiv (Equiv.prodComm (Fin N) ZType)).symm
    rw [hswap_G]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcoefW_mul_z0 (MD o α) (V_mat α j)
      (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hMD_coef, ite_eq_right (fun h => hz' h.1)]),
      ite_eq_left hsq]
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    have hsign_swap : ∀ (μ ν : K →₀ ℕ),
        μ + ν = m →
        (oddDegree p μ : ZMod 2) = (deg o : ZMod 2) + (deg α : ZMod 2) →
        (((-1 : ℤ) ^ koszulExponent p μ ν : ℤ) : ℂ) * sgn μ (deg o) * sgn ν (deg α) =
          sgn m (deg o) * (((-1 : ℤ) ^ bulkCrossExp degK ν μ : ℤ) : ℂ) := by
      intro μ ν hμν hpar_μ
      rw [hkoszul_eq]
      dsimp only [sgn]
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← pow_add, ← pow_add, ← pow_add]
      refine bulkNegOnePow_eq_of_cast_eq ?_
      have hcross := bulkCrossExp_cast_add degK μ ν
      have hdiag0 : (((μ.sum fun i e => if Odd (degK i) then e * ν i else 0 : ℕ) : ℕ) : ZMod 2) = 0 := by
        simp only [Finsupp.sum, Nat.cast_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : Odd (degK i)
        · rw [ite_eq_left hi]
          have hle := (hsq_iff m).mp hsq i hi
          rw [← hμν, Finsupp.add_apply] at hle
          have h0 : μ i * ν i = 0 := by
            by_cases h1 : μ i = 0
            · rw [h1, zero_mul]
            · have h2 : ν i = 0 := by omega
              rw [h2, mul_zero]
          rw [h0, Nat.cast_zero]
        · rw [ite_eq_right hi, Nat.cast_zero]
      rw [hdiag0, add_zero, ← hodd_eq μ, ← hodd_eq ν] at hcross
      have hm_odd : (oddDegree p m : ZMod 2) = (oddDegree p μ : ZMod 2) + (oddDegree p ν : ZMod 2) := by
        rw [← hμν, hodd_eq, hodd_eq, hodd_eq, bulkOddExp_add, Nat.cast_add]
      simp only [Nat.cast_add, Nat.cast_mul, hm_odd]
      have hsub : ∀ c1 c2 oμ oν do' dα : ZMod 2,
          c1 + c2 = oμ * oν → oμ = do' + dα →
          c1 + oμ * do' + oν * dα = (oμ + oν) * do' + c2 := by decide
      exact hsub _ _ _ _ _ _ hcross hpar_μ
    have hGα_fin : (Function.support fun z : ZType => Gterm (z, α)).Finite :=
      (hGfin.image Prod.fst).subset fun z hz => ⟨(z, α), hz, rfl⟩
    have hpar_sM : ∀ (l₁ : Λ × ℤ) (μ : K →₀ ℕ) (dd : C) (φ : (Λ × ℤ) × (K →₀ ℕ))
        (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))) (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
        (ex dd, 0) + φ + Λ₁.sum = (l₁, μ) →
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
        ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod ≠ 0 →
        b.repr (divisorLetterFamily wt ξ τ φ.1 φ.2) i₀ ≠ 0 →
        b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 →
        (oddDegree p μ : ZMod 2) = (deg o : ZMod 2) + (deg α : ZMod 2) := by
      intro l₁ μ dd φ Λ₁ P₁ i₀ hsum hlen hprod_Λ hrep_φ hrep_Q
      have : IsProjective Y.over.hom := Y.projective
      have : IsProper Y.over.hom := inferInstance
      have : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.over.hom)
      have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
        SmoothOfRelativeDimension.of_isIntegral Y.over.hom
      have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
          (Y.over.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have hpar_zmod : ∀ (l' : Λ × ℤ) (u : K →₀ ℕ) (r : Fin N),
          b.repr (τ l' u) r ≠ 0 → (deg r : ZMod 2) = (oddDegree p u : ZMod 2) := by
        intro l' u r hr
        have hcomp := bulkRepr_ne_zero_component_ne_zero Y b deg hb _ _ hr
        have hiff := (hτ_par l' u (deg r) hcomp).trans (bulkOddExp_parity degK u)
        rw [← hodd_eq u] at hiff
        rcases hz2 (deg r : ZMod 2) with h0 | h1
        · rw [h0]
          rcases hz2 (oddDegree p u : ZMod 2) with h0' | h1'
          · exact h0'.symm
          · exfalso
            have ho : Odd (deg r) := hiff.mpr (ZMod.natCast_eq_one_iff_odd.mp h1')
            exact zero_ne_one (h0.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho))
        · rw [h1]
          exact (ZMod.natCast_eq_one_iff_odd.mpr (hiff.mp (ZMod.natCast_eq_one_iff_odd.mp h1))).symm
      have hdeg_i0 : (deg i₀ : ZMod 2) = (oddDegree p φ.2 : ZMod 2) := by
        have hcomp := bulkRepr_ne_zero_component_ne_zero Y b deg hb _ _ hrep_φ
        have hiff := (hdiv_par φ.1 φ.2 (deg i₀) hcomp).trans (bulkOddExp_parity degK φ.2)
        rw [← hodd_eq φ.2] at hiff
        rcases hz2 (deg i₀ : ZMod 2) with h0 | h1
        · rw [h0]
          rcases hz2 (oddDegree p φ.2 : ZMod 2) with h0' | h1'
          · exact h0'.symm
          · exfalso
            have ho : Odd (deg i₀) := hiff.mpr (ZMod.natCast_eq_one_iff_odd.mp h1')
            exact zero_ne_one (h0.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho))
        · rw [h1]
          exact (ZMod.natCast_eq_one_iff_odd.mpr (hiff.mp (ZMod.natCast_eq_one_iff_odd.mp h1))).symm
      have hdeg_P1 : ((P₁.sum fun r e => (e : ℤ) * ((deg r : ℤ) - 2) : ℤ) : ZMod 2) =
          (oddDegree p Λ₁.sum.2 : ZMod 2) := by
        have h1 : ((P₁.sum fun r e => (e : ℤ) * ((deg r : ℤ) - 2) : ℤ) : ZMod 2) =
            ((P₁.toMultiset.sort (· ≤ ·)).map fun r => (deg r : ZMod 2)).sum := by
          have hcast : ((P₁.sum fun r e => (e : ℤ) * ((deg r : ℤ) - 2) : ℤ) : ZMod 2) =
              P₁.sum fun r e => (e : ZMod 2) * (deg r : ZMod 2) := by
            simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
            refine Finset.sum_congr rfl fun r _ => ?_
            have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
            rw [h2z, sub_zero]
          rw [hcast]
          have hms : ((P₁.toMultiset.sort (· ≤ ·)).map fun r => (deg r : ZMod 2)).sum =
              (P₁.toMultiset.map fun r => (deg r : ZMod 2)).sum := by
            rw [← Multiset.sort_eq P₁.toMultiset (· ≤ ·), Multiset.map_coe]; simp
          rw [hms]
          have hsum_ms : ∀ Q : Fin N →₀ ℕ,
              Q.sum (fun r e => (e : ZMod 2) * (deg r : ZMod 2)) =
                (Q.toMultiset.map fun r => (deg r : ZMod 2)).sum := by
            intro Q
            induction Q using Finsupp.induction_linear with
            | zero => simp
            | add f₁ f₂ ih₁ ih₂ =>
              rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add,
                Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring), ih₁, ih₂]
            | single r e =>
              rw [Finsupp.toMultiset_single, Finsupp.sum_single_index (by simp),
                Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
                nsmul_eq_mul]
          exact hsum_ms P₁
        rw [h1, hodd_eq, bulkOddExp_sum_cast]
        have hlen' : Λ₁.length = (P₁.toMultiset.sort (· ≤ ·)).length := hlen.symm
        have hlist : ((P₁.toMultiset.sort (· ≤ ·)).map fun r => (deg r : ZMod 2)) =
            Λ₁.map fun y => ((bulkOddExp degK y.2 : ℕ) : ZMod 2) := by
          refine List.ext_getElem (by simp [hlen]) fun j' h1' h2' => ?_
          simp only [List.getElem_map]
          have hj' : j' < Λ₁.length := by simpa using h2'
          have hlj : j' < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hlen, min_self]; exact hj'
          have hmem : (Λ₁[j']'hj', (P₁.toMultiset.sort (· ≤ ·))[j']'(hlen' ▸ hj')) ∈
              Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[j']'hlj =
                (Λ₁[j']'hj', (P₁.toMultiset.sort (· ≤ ·))[j']'(hlen' ▸ hj')) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hlj
          have hrne : b.repr (τ (Λ₁[j']'hj').1 (Λ₁[j']'hj').2)
              ((P₁.toMultiset.sort (· ≤ ·))[j']'(hlen' ▸ hj')) ≠ 0 := by
            intro h0; exact hprod_Λ (List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, h0⟩))
          rw [← hodd_eq]
          exact hpar_zmod _ _ _ hrne
        rw [hlist]
      have hwt := bulkProdOrd_weight Y b deg hb B cor hIn i₀ α dd P₁ o hrep_Q
      have hwt2 := congrArg (fun z : ℤ => (z : ZMod 2)) hwt
      have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [Int.cast_add, Int.cast_mul, h2z, zero_mul, add_zero, Int.cast_add, Int.cast_add,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, hdeg_i0, hdeg_P1] at hwt2
      have hμ_sum : μ = φ.2 + Λ₁.sum.2 := by
        have := congrArg Prod.snd hsum; simpa using this.symm
      have hodd_μ : (oddDegree p μ : ZMod 2) = (oddDegree p φ.2 : ZMod 2) + (oddDegree p Λ₁.sum.2 : ZMod 2) := by
        rw [hμ_sum, hodd_eq, hodd_eq, hodd_eq, bulkOddExp_add, Nat.cast_add]
      have hsolve : ∀ x y w : ZMod 2, y = x + w → x = y + w := by decide
      exact hsolve _ _ _ (by rw [hwt2, hodd_μ]; ring)
    have hterm_M : ∀ (dd : Wdeg × Wdeg) (mm : (K →₀ ℕ) × (K →₀ ℕ)) (kk : ℤ × ℤ),
        dd.1 + dd.2 = d → mm.1 + mm.2 = m → kk.1 + kk.2 = k →
        (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
          (coefW (MD o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
        ∑ᶠ sM : MType,
          Gterm ((sM.1, ((dd.2.val, kk.2), mm.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α) := by
      intro dd mm kk hdd hmm hkk
      have hsq1 : OddSquarefree p mm.1 := by
        rw [hsq_iff]; intro i hi
        have := (hsq_iff m).mp hsq i hi; rw [← hmm, Finsupp.add_apply] at this; omega
      have hsq2 : OddSquarefree p mm.2 := by
        rw [hsq_iff]; intro i hi
        have := (hsq_iff m).mp hsq i hi; rw [← hmm, Finsupp.add_apply] at this; omega
      dsimp only [coefW]; rw [hMD_coef, ite_eq_left ⟨rfl, hsq1⟩, hV_coef, ite_eq_left ⟨Int.natCast_nonneg n, hsq2⟩,
        Int.toNat_natCast]
      have hmul_pull : (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            ((sgn mm.1 (deg o) *
              ∑ᶠ sM : MType,
                if (ex sM.1, 0) + sM.2.1 + sM.2.2.1.sum = ((dd.1.val, kk.1), mm.1) ∧
                    (sM.2.2.2.1.toMultiset.sort (· ≤ ·)).length = sM.2.2.1.length then
                  ch sM.1 *
                  ((bulkKoszulSign degK (((sM.2.1 :: sM.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  ((sM.2.2.1.zip (sM.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                  b.repr (divisorLetterFamily wt ξ τ sM.2.1.1 sM.2.1.2) sM.2.2.2.2 *
                  b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                    (b sM.2.2.2.2) (decide (deg sM.2.2.2.2 % 2 = 1)) (b α) sM.1 sM.2.2.2.1) o
                else 0) *
            (sgn mm.2 (deg α) * b.repr ((v j (dd.2.val, kk.2) mm.2).coeff n) α)) =
          (((((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) * sgn mm.1 (deg o) * sgn mm.2 (deg α)) *
            b.repr ((v j (dd.2.val, kk.2) mm.2).coeff n) α) •
            ∑ᶠ sM : MType,
              if (ex sM.1, 0) + sM.2.1 + sM.2.2.1.sum = ((dd.1.val, kk.1), mm.1) ∧
                  (sM.2.2.2.1.toMultiset.sort (· ≤ ·)).length = sM.2.2.1.length then
                ch sM.1 *
                ((bulkKoszulSign degK (((sM.2.1 :: sM.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((sM.2.2.1.zip (sM.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                b.repr (divisorLetterFamily wt ξ τ sM.2.1.1 sM.2.1.2) sM.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b sM.2.2.2.2) (decide (deg sM.2.2.2.2 % 2 = 1)) (b α) sM.1 sM.2.2.2.1) o
              else 0 := by
        rw [smul_eq_mul]; ring
      rw [hmul_pull, smul_finsum]
      refine finsum_congr fun sM => ?_
      obtain ⟨ddC, φ, Λ₁, P₁, i₀⟩ := sM
      have hcond_iff :
          ((ex ddC, 0) + φ + Λ₁.sum = ((dd.1.val, kk.1), mm.1) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length) ↔
          ((ex ddC, 0) + ((dd.2.val, kk.2), mm.2) + φ + Λ₁.sum = ((d.val, k), m) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length) := by
        have hadd_eq : ((dd.1.val, kk.1), mm.1) + ((dd.2.val, kk.2), mm.2) = ((d.val, k), m) := by
          refine Prod.ext (Prod.ext ?_ hkk) hmm
          exact congrArg Subtype.val hdd
        refine and_congr_left fun _ => ?_
        constructor
        · intro h
          calc (ex ddC, 0) + ((dd.2.val, kk.2), mm.2) + φ + Λ₁.sum
              = ((ex ddC, 0) + φ + Λ₁.sum) + ((dd.2.val, kk.2), mm.2) := by abel
            _ = ((dd.1.val, kk.1), mm.1) + ((dd.2.val, kk.2), mm.2) := by rw [h]
            _ = ((d.val, k), m) := hadd_eq
        · intro h
          have h1 : ((ex ddC, 0) + φ + Λ₁.sum) + ((dd.2.val, kk.2), mm.2) =
              ((dd.1.val, kk.1), mm.1) + ((dd.2.val, kk.2), mm.2) := by
            rw [hadd_eq, ← h]; abel
          exact add_right_cancel h1
      dsimp only [Gterm]
      by_cases hc : (ex ddC, 0) + φ + Λ₁.sum = ((dd.1.val, kk.1), mm.1) ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length
      · rw [ite_eq_left hc, ite_eq_left (hcond_iff.mp hc), smul_eq_mul]
        by_cases hzero :
            ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod = 0 ∨
            b.repr (divisorLetterFamily wt ξ τ φ.1 φ.2) i₀ = 0 ∨
            b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
              (b i₀) (decide (deg i₀ % 2 = 1)) (b α) ddC P₁) o = 0
        · rcases hzero with h0 | h0 | h0 <;> rw [h0] <;> ring
        · push Not at hzero
          obtain ⟨hprod_Λ, hrep_φ, hrep_Q⟩ := hzero
          have hpar1 := hpar_sM (dd.1.val, kk.1) mm.1 ddC φ Λ₁ P₁ i₀ hc.1 hc.2 hprod_Λ hrep_φ hrep_Q
          have hsw := hsign_swap mm.1 mm.2 hmm hpar1
          have hsign_in :
              (((-1 : ℤ) ^ bulkCrossExp degK mm.2 mm.1 : ℤ) : ℂ) *
                ((bulkKoszulSign degK (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
              bulkStarSignIn degK ((dd.2.val, kk.2), mm.2) φ Λ₁ := by
            rw [bulkStarSignIn_def]
            have hflat : ((((dd.2.val, kk.2), mm.2) :: φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
                mm.2.toMultiset.sort (· ≤ ·) ++
                  ((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) := rfl
            have hconcat : (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) : Multiset K) =
                mm.1.toMultiset := by
              have h1 : ((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
                  (((φ :: Λ₁).map Prod.snd).flatMap fun u => u.toMultiset.sort (· ≤ ·)) := by
                rw [List.flatMap_map]
              have hsum2 : ((φ :: Λ₁).map Prod.snd).sum = mm.1 := by
                rw [List.map_cons, List.sum_cons, bulkListSum_snd]
                have := congrArg Prod.snd hc.1; simpa using this
              rw [h1, bulkConcatSort_multiset, hsum2]
            rw [hflat, bulkKoszulSign_append_get, bulkKoszulSign_sort_get, one_mul,
              bulkCrossList_sort_of_multiset degK mm.2 mm.1 _ hconcat, Int.cast_mul, mul_comm]
          rw [bulkStarFamilySign_of_even degK 0 ⟨0, rfl⟩, ← hsign_in]
          calc ((((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) * sgn mm.1 (deg o) * sgn mm.2 (deg α)) *
                b.repr ((v j (dd.2.val, kk.2) mm.2).coeff n) α *
                (ch ddC *
                  ((bulkKoszulSign degK (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                  b.repr (divisorLetterFamily wt ξ τ φ.1 φ.2) i₀ *
                  b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                    (b i₀) (decide (deg i₀ % 2 = 1)) (b α) ddC P₁) o)
              = (sgn m (deg o) * (((-1 : ℤ) ^ bulkCrossExp degK mm.2 mm.1 : ℤ) : ℂ)) *
                b.repr ((v j (dd.2.val, kk.2) mm.2).coeff n) α *
                (ch ddC *
                  ((bulkKoszulSign degK (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                  b.repr (divisorLetterFamily wt ξ τ φ.1 φ.2) i₀ *
                  b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                    (b i₀) (decide (deg i₀ % 2 = 1)) (b α) ddC P₁) o) := by rw [hsw]
            _ = _ := by ring
      · rw [ite_eq_right hc, ite_eq_right (mt hcond_iff.mpr hc), smul_zero]
    let extraK : Finset (ℤ × ℤ) := hGα_fin.toFinset.image fun z => (k - z.2.1.1.2, z.2.1.1.2)
    let Kset (dd : Wdeg × Wdeg) (mm : (K →₀ ℕ) × (K →₀ ℕ)) : Finset (ℤ × ℤ) :=
      Finset.antidiagonal (((MD o α).coeff dd.1).coeff mm.1).isPWO_support
        (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k ∪ extraK
    have hKset_sum : ∀ dd mm, ∀ kk ∈ Kset dd mm, kk.1 + kk.2 = k := by
      intro dd mm kk hkk
      rcases Finset.mem_union.mp hkk with h1 | h2
      · exact (Finset.mem_antidiagonal.mp h1).2.2
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h2; omega
    have hKset_eq : ∀ dd mm,
        (∑ kk ∈ Finset.antidiagonal (((MD o α).coeff dd.1).coeff mm.1).isPWO_support
            (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
          coefW (MD o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
        ∑ kk ∈ Kset dd mm,
          coefW (MD o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ) := by
      intro dd mm
      refine Finset.sum_subset Finset.subset_union_left fun kk hkk hnot => ?_
      have hsum_kk := hKset_sum dd mm kk hkk
      by_contra hne
      apply hnot
      refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, hsum_kk⟩
      · refine (HahnSeries.mem_support _ _).mpr fun h0 => left_ne_zero_of_mul hne ?_
        dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · refine (HahnSeries.mem_support _ _).mpr fun h0 => right_ne_zero_of_mul hne ?_
        dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hLHS_expand : (∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            ∑ kk ∈ Finset.antidiagonal (((MD o α).coeff dd.1).coeff mm.1).isPWO_support
                (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
              coefW (MD o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
        ∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ kk ∈ Kset dd mm,
          ∑ᶠ sM : MType,
            Gterm ((sM.1, ((dd.2.val, kk.2), mm.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α) := by
      refine Finset.sum_congr rfl fun dd hdd => Finset.sum_congr rfl fun mm hmm => ?_
      rw [hKset_eq dd mm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun kk hkk =>
        hterm_M dd mm kk ((Set.Finite.mem_toFinset _).mp hdd) (Finset.HasAntidiagonal.mem_antidiagonal.mp hmm)
          (hKset_sum dd mm kk hkk)
    rw [hLHS_expand]
    let Triple := (Wdeg × Wdeg) × ((K →₀ ℕ) × (K →₀ ℕ)) × (ℤ × ℤ)
    let Tset : Finset Triple :=
      sD.biUnion fun dd =>
        (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
          (Kset dd mm).image fun kk => (dd, mm, kk)
    have hLHS_T : (∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ kk ∈ Kset dd mm,
          ∑ᶠ sM : MType,
            Gterm ((sM.1, ((dd.2.val, kk.2), mm.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α)) =
        ∑ t ∈ Tset, ∑ᶠ sM : MType,
          Gterm ((sM.1, ((t.1.2.val, t.2.2.2), t.2.1.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α) := by
      have hdisj1 : Set.PairwiseDisjoint (sD : Set (Wdeg × Wdeg)) (fun dd =>
          (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm => (Kset dd mm).image fun kk => (dd, mm, kk)) := by
        intro d1 _ d2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, h⟩ := hx2
        exact hne (congrArg Prod.fst h).symm
      have hdisj2 : ∀ dd ∈ sD, Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal m : Set ((K →₀ ℕ) × (K →₀ ℕ)))
          (fun mm => (Kset dd mm).image fun kk => (dd, mm, kk)) := by
        intro dd _ m1 _ m2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
        exact hne (congrArg (fun r : Triple => r.2.1) h).symm
      dsimp only [Tset]
      rw [Finset.sum_biUnion hdisj1]
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [Finset.sum_biUnion (hdisj2 dd hdd)]
      refine Finset.sum_congr rfl fun mm _ => ?_
      rw [Finset.sum_image (fun k1 _ k2 _ h => congrArg (fun r : Triple => r.2.2) h)]
    rw [hLHS_T]
    let packT : Triple × MType → ℂ := fun p =>
      if p.1 ∈ Tset then
        Gterm ((p.2.1, ((p.1.1.2.val, p.1.2.2.2), p.1.2.1.2), p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2), α)
      else 0
    let encT : Triple × MType → ZType := fun p =>
      (p.2.1, ((p.1.1.2.val, p.1.2.2.2), p.1.2.1.2), p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
    have hTset_props : ∀ t ∈ Tset, t.1.1 + t.1.2 = d ∧ t.2.1.1 + t.2.1.2 = m ∧ t.2.2.1 + t.2.2.2 = k := by
      intro t ht
      simp only [Tset, Finset.mem_biUnion, Finset.mem_image] at ht
      obtain ⟨dd, hdd, mm, hmm, kk, hkk, rfl⟩ := ht
      exact ⟨(Set.Finite.mem_toFinset _).mp hdd, Finset.HasAntidiagonal.mem_antidiagonal.mp hmm,
        hKset_sum dd mm kk hkk⟩
    have hencT_inj : ∀ p₁ p₂ : Triple × MType, p₁.1 ∈ Tset → p₂.1 ∈ Tset →
        encT p₁ = encT p₂ → p₁ = p₂ := by
      rintro ⟨⟨⟨d1a, d1b⟩, ⟨m1a, m1b⟩, ⟨k1a, k1b⟩⟩, s1⟩
             ⟨⟨⟨d2a, d2b⟩, ⟨m2a, m2b⟩, ⟨k2a, k2b⟩⟩, s2⟩ ht1 ht2 heq
      have ⟨hd1, hm1, hk1⟩ := hTset_props _ ht1
      have ⟨hd2, hm2, hk2⟩ := hTset_props _ ht2
      dsimp only [encT] at heq
      have hψ : ((d1b.val, k1b), m1b) = ((d2b.val, k2b), m2b) := congrArg (fun z : ZType => z.2.1) heq
      have hd_b : d1b = d2b := Subtype.ext (congrArg (fun x => x.1.1) hψ)
      have hk_b : k1b = k2b := congrArg (fun x => x.1.2) hψ
      have hm_b : m1b = m2b := congrArg Prod.snd hψ
      have hd_a : d1a = d2a := Subtype.ext (by
        have h1 : d1a.val + d1b.val = d.val := congrArg Subtype.val hd1
        have h2 : d2a.val + d2b.val = d.val := congrArg Subtype.val hd2
        have : d1a.val + d1b.val = d2a.val + d1b.val := by rw [h1, ← h2, hd_b]
        exact add_right_cancel this)
      have hm_a : m1a = m2a := by
        have : m1a + m1b = m2a + m1b := by rw [hm1, ← hm2, hm_b]
        exact add_right_cancel this
      have hk_a : k1a = k2a := by have h1k : k1a + k1b = k := hk1; have h2k : k2a + k2b = k := hk2; omega
      have hs : s1 = s2 := by
        rcases s1 with ⟨a1, a2, a3, a4, a5⟩; rcases s2 with ⟨b1, b2, b3, b4, b5⟩
        have h1 := congrArg (fun z : ZType => z.1) heq
        have h3 := congrArg (fun z : ZType => z.2.2.1) heq
        have h4 := congrArg (fun z : ZType => z.2.2.2.1) heq
        have h5 := congrArg (fun z : ZType => z.2.2.2.2.1) heq
        have h6 := congrArg (fun z : ZType => z.2.2.2.2.2) heq
        dsimp only at h1 h3 h4 h5 h6
        rw [h1, h3, h4, h5, h6]
      rw [hd_a, hd_b, hm_a, hm_b, hk_a, hk_b, hs]
    have hpackT_fin : (Function.support packT).Finite := by
      refine Set.Finite.of_finite_image (f := encT) ?_ ?_
      · refine hGα_fin.subset ?_
        rintro _ ⟨p, hp, rfl⟩
        rw [Function.mem_support] at hp
        have ht : p.1 ∈ Tset := by by_contra h; exact hp (ite_eq_right h)
        rw [show packT p = Gterm (encT p, α) from ite_eq_left ht] at hp
        exact hp
      · intro p₁ hp₁ p₂ hp₂ heq
        have ht1 : p₁.1 ∈ Tset := by by_contra h; exact hp₁ (ite_eq_right h)
        have ht2 : p₂.1 ∈ Tset := by by_contra h; exact hp₂ (ite_eq_right h)
        exact hencT_inj p₁ p₂ ht1 ht2 heq
    have hLHS_pack : (∑ t ∈ Tset, ∑ᶠ sM : MType,
          Gterm ((sM.1, ((t.1.2.val, t.2.2.2), t.2.1.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α)) =
        ∑ᶠ p : Triple × MType, packT p := by
      rw [finsum_curry packT hpackT_fin]
      have hsupp : Function.support (fun t : Triple => ∑ᶠ sM, packT (t, sM)) ⊆ ↑Tset := by
        intro t ht
        rw [Function.mem_support] at ht
        by_contra hnot
        exact ht (finsum_eq_zero_of_forall_eq_zero fun sM => ite_eq_right hnot)
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun t ht => finsum_congr fun sM => (ite_eq_left ht).symm
    rw [hLHS_pack,
      finsum_eq_sum_of_support_subset packT (s := hpackT_fin.toFinset)
        (fun x hx => Finset.mem_coe.mpr (hpackT_fin.mem_toFinset.mpr hx)),
      finsum_eq_sum_of_support_subset (fun z => Gterm (z, α)) (s := hGα_fin.toFinset)
        (fun x hx => Finset.mem_coe.mpr (hGα_fin.mem_toFinset.mpr hx))]
    refine Finset.sum_bij (fun p _ => encT p) ?_ ?_ ?_ ?_
    · intro p hp
      have hpne : packT p ≠ 0 := hpackT_fin.mem_toFinset.mp hp
      have ht : p.1 ∈ Tset := by by_contra h; exact hpne (ite_eq_right h)
      rw [show packT p = Gterm (encT p, α) from ite_eq_left ht] at hpne
      exact hGα_fin.mem_toFinset.mpr hpne
    · intro p₁ hp₁ p₂ hp₂ heq
      have ht1 : p₁.1 ∈ Tset := by by_contra h; exact (hpackT_fin.mem_toFinset.mp hp₁) (ite_eq_right h)
      have ht2 : p₂.1 ∈ Tset := by by_contra h; exact (hpackT_fin.mem_toFinset.mp hp₂) (ite_eq_right h)
      exact hencT_inj p₁ p₂ ht1 ht2 heq
    · intro z hz
      have hzne : Gterm (z, α) ≠ 0 := hGα_fin.mem_toFinset.mp hz
      obtain ⟨ddC, ψ, φ, Λ₁, P₁, i₀⟩ := z
      dsimp only [Gterm] at hzne
      have hc : (ex ddC, 0) + ψ + φ + Λ₁.sum = ((d.val, k), m) ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length := by
        by_contra hc; exact hzne (ite_eq_right hc)
      rw [ite_eq_left hc] at hzne
      have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul hzne)
      have hvco := right_ne_zero_of_mul h1
      have hvne : v j ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
      have hψ_mem : ψ.1.1 ∈ Wdeg := by by_contra hnot; exact hvne (hv_supp j ψ.1 ψ.2 hnot)
      have h2 := left_ne_zero_of_mul h1
      have hφ_mem : φ.1.1 ∈ Wdeg := by
        by_contra hnot
        exact right_ne_zero_of_mul h2 (by rw [hdiv_supp φ.1 _ hnot, map_zero, Finsupp.zero_apply])
      have hΛ_mem : Λ₁.sum.1.1 ∈ Wdeg := by
        have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
        have hall : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg := by
          intro y hy
          by_contra hnot
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
          have hli : idx < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hc.2, min_self]; exact hidx
          have hmem : (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
              Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hli
          apply hprod
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
          rw [hτ_supp _ _ hnot, map_zero, Finsupp.zero_apply]
        have hsum_mem : ∀ L : List ((Λ × ℤ) × (K →₀ ℕ)), (∀ y ∈ L, y.1.1 ∈ Wdeg) → L.sum.1.1 ∈ Wdeg := by
          intro L
          induction L with
          | nil => intro _; exact Wdeg.zero_mem
          | cons y ys ih =>
            intro hL
            exact Wdeg.add_mem (hL y List.mem_cons_self) (ih fun y' hy' => hL y' (List.mem_cons_of_mem y hy'))
        exact hsum_mem Λ₁ hall
      let d1 : Wdeg := ⟨(ex ddC).1 + φ.1.1 + Λ₁.sum.1.1, Wdeg.add_mem (Wdeg.add_mem (hexMem ddC) hφ_mem) hΛ_mem⟩
      let d2 : Wdeg := ⟨ψ.1.1, hψ_mem⟩
      have hd12 : d1 + d2 = d := Subtype.ext (by
        have hsum := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hc.1
        change (ex ddC).1 + ψ.1.1 + φ.1.1 + Λ₁.sum.1.1 = d.val at hsum
        change (ex ddC).1 + φ.1.1 + Λ₁.sum.1.1 + ψ.1.1 = d.val
        rw [← hsum]; abel)
      let m1 : K →₀ ℕ := φ.2 + Λ₁.sum.2
      let m2 : K →₀ ℕ := ψ.2
      have hm12 : m1 + m2 = m := by
        have hsum := congrArg Prod.snd hc.1
        change 0 + ψ.2 + φ.2 + Λ₁.sum.2 = m at hsum
        change φ.2 + Λ₁.sum.2 + ψ.2 = m
        rw [zero_add] at hsum; rw [← hsum]; abel
      let k1 : ℤ := k - ψ.1.2
      let k2 : ℤ := ψ.1.2
      let t : Triple := ((d1, d2), (m1, m2), (k1, k2))
      have ht : t ∈ Tset := by
        refine Finset.mem_biUnion.mpr ⟨(d1, d2), (Set.Finite.mem_toFinset _).mpr hd12,
          Finset.mem_biUnion.mpr ⟨(m1, m2), Finset.HasAntidiagonal.mem_antidiagonal.mpr hm12,
          Finset.mem_image.mpr ⟨(k1, k2), Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(ddC, ψ, φ, Λ₁, P₁, i₀), hz, rfl⟩), rfl⟩⟩⟩
      let p0 : Triple × MType := (t, (ddC, φ, Λ₁, P₁, i₀))
      have henc : encT p0 = (ddC, ψ, φ, Λ₁, P₁, i₀) := rfl
      refine ⟨p0, hpackT_fin.mem_toFinset.mpr ?_, henc⟩
      rw [Function.mem_support, show packT p0 = Gterm (encT p0, α) from ite_eq_left ht, henc]
      exact hGα_fin.mem_toFinset.mp hz
    · intro p hp
      have ht : p.1 ∈ Tset := by by_contra h; exact (hpackT_fin.mem_toFinset.mp hp) (ite_eq_right h)
      exact ite_eq_left ht

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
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
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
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

/-- Construction of the `z = 0` quantum-product matrix `M_a(τ)` in `Matrix (Fin N) (Fin N) RW`
associated to a parity-preserving bulk point `τ`, together with its exact coefficient formula
and its parity homogeneity `(oddDegree p m : ZMod 2) = p a + deg o + deg α`. -/
theorem exists_bulkStarMatrix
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
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_par : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hlow_M : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          τ φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
          (∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0) →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → False)
    (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    ∃ M : K → Matrix (Fin N) (Fin N) RW,
      (∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
        coefW (M a o α) d m k z =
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
                  (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                    b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
                  b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                    (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
                else 0
          else 0) ∧
      (∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
        (((M a o α).coeff d).coeff m) ≠ 0 →
          (oddDegree p m : ZMod 2) = p a + (deg o : ZMod 2) + (deg α : ZMod 2)) := by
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
  let rawCoeff (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ) : ℂ :=
    if OddSquarefree p m then
      sgn m (deg o) *
        ∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
          if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
              (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
            ch s.1 *
            ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
            (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
              b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
            b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
              (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
          else 0
    else 0
  have hraw_low : ∀ a o α d m, ∃ low : ℤ, ∀ k < low, rawCoeff a o α d m k = 0 := by
    intro a o α d m
    obtain ⟨low, hlow⟩ := hlow_M a o α d m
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
            (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
              b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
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
        have hφ_ne : τ φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 := by
          intro h0
          apply right_ne_zero_of_mul h1
          rw [h0, map_zero, Finsupp.zero_apply, mul_zero]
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
  let laurentEntry (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) : A∞ :=
    { coeff := fun k => LaurentPolynomial.C (rawCoeff a o α d m k)
      isPWO_support' := by
        obtain ⟨low, hlow⟩ := hraw_low a o α d m
        have hbdd : BddBelow (Function.support fun k => LaurentPolynomial.C (rawCoeff a o α d m k)) := by
          refine ⟨low, fun k hk => ?_⟩
          rw [Function.mem_support] at hk
          by_contra hlt
          push Not at hlt
          exact hk (by rw [hlow k hlt, map_zero])
        exact hbdd.isWF.isPWO }
  let M (a : K) : Matrix (Fin N) (Fin N) RW := fun o α =>
    { coeff := fun d =>
        ⟨fun m => laurentEntry a o α d m, fun hnsq => by
          refine HahnSeries.ext (funext fun k => ?_)
          change LaurentPolynomial.C (rawCoeff a o α d _ k) = 0
          dsimp only [rawCoeff]
          rw [ite_eq_right hnsq, map_zero]⟩
      finite_lt := fun c => (hfin_eW c).subset fun d hd => hd.2 }
  have hM_coef : ∀ a o α d m k z,
      coefW (M a o α) d m k z =
        if z = 0 ∧ OddSquarefree p m then
          sgn m (deg o) *
            ∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                  b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0 := by
    intro a o α d m k z
    change (LaurentPolynomial.C (rawCoeff a o α d m k)).coeff z = _
    rw [LaurentPolynomial.C_apply]
    dsimp only [rawCoeff]
    by_cases hz : z = 0
    · by_cases hsq : OddSquarefree p m
      · rw [ite_eq_left hz, ite_eq_left hsq, ite_eq_left ⟨hz, hsq⟩]
      · rw [ite_eq_left hz, ite_eq_right hsq, ite_eq_right (fun h => hsq h.2)]
    · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.1)]
  refine ⟨M, hM_coef, ?_⟩
  -- Prove parity: `(oddDegree p m : ZMod 2) = p a + (deg o : ZMod 2) + (deg α : ZMod 2)`.
  intro a o α d m hne
  have hex_k : ∃ k : ℤ, rawCoeff a o α d m k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine HahnSeries.ext (funext fun k => ?_)
    change LaurentPolynomial.C (rawCoeff a o α d m k) = 0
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
        (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
          b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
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
  have hrep_φ : b.repr (τ φ.1 (φ.2 + Finsupp.single a 1)) i₀ ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hleft)
  have hprod_Λ : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map
      fun r => b.repr (τ r.1.1 r.1.2) r.2).prod ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hleft)
  -- Helper: `oddDegree p u = bulkOddExp degK u`
  have hodd_eq : ∀ u : K →₀ ℕ, oddDegree p u = bulkOddExp degK u := fun u => by
    rw [oddDegree_apply, bulkOddExp_def]
    refine Finsupp.sum_congr fun i _ => ?_
    by_cases h : p i = 1
    · rw [ite_eq_left h, ite_eq_left ((hp i).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun ho => h ((hp i).mp ho))]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hz2_add : ∀ x : ZMod 2, x + x = 0 := by decide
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
  -- 1. `deg i₀ ≡ oddDegree p φ.2 + p a (mod 2)`
  have hdeg_i0 : (deg i₀ : ZMod 2) = (oddDegree p φ.2 : ZMod 2) + p a := by
    rw [hpar_zmod _ _ i₀ hrep_φ, oddDegree_apply, oddDegree_apply,
      Finsupp.sum_add_index' (by intro i; simp)
        (by intro i e₁ e₂; by_cases h : p i = 1 <;> simp [h]),
      Finsupp.sum_single_index (by simp), Nat.cast_add]
    rcases hz2 (p a) with h | h <;> simp [h]
  -- 2. `P₁.sum (fun r n => n * deg r) ≡ oddDegree p Λ₁.sum.2 (mod 2)`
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
  -- 3. `bulkProdOrd_weight` mod 2
  have hwt := bulkProdOrd_weight Y b deg hb B cor hIn i₀ α dd P₁ o hrep_Q
  have hwt2 := congrArg (fun z : ℤ => (z : ZMod 2)) hwt
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [Int.cast_add, Int.cast_mul, h2z, zero_mul, add_zero, Int.cast_add, Int.cast_add,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, hdeg_i0, hdeg_P1] at hwt2
  have hm_sum : m = φ.2 + Λ₁.sum.2 := by
    have := congrArg Prod.snd hc.1; simpa using this.symm
  have hodd_m : (oddDegree p m : ZMod 2) = (oddDegree p φ.2 : ZMod 2) + (oddDegree p Λ₁.sum.2 : ZMod 2) := by
    rw [hm_sum, hodd_eq, hodd_eq, hodd_eq, bulkOddExp_add, Nat.cast_add]
  -- `deg o = oddDegree p φ.2 + p a + deg α + oddDegree p Λ₁.sum.2` in `ZMod 2`
  have hsolve : ∀ x y z w : ZMod 2, y = x + z + w → x = z + y + w := by decide
  have hwt2' : (deg o : ZMod 2) = (oddDegree p m : ZMod 2) + p a + (deg α : ZMod 2) := by
    rw [hwt2, hodd_m]; ring
  exact hsolve _ _ _ _ hwt2'

/-- Matrix representation of `bulkVPrime`: for a family `v` represented by a nonnegative-`z`
matrix `V_mat`, the `(o, j)` entry of `D_mat a V_mat + M_a(τ) * V_mat` at `(d, m, k, n)` equals
`sgn m (deg o)` times the `o`-th basis coordinate of `(bulkVPrime ... τ (v j) a (d, k) m).coeff n`,
and vanishes for `z < 0`. -/
theorem bulkVPrime_eq_matrix_deriv_add_mul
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
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_supp : ∀ l m, l.1 ∉ Wdeg → τ l m = 0)
    (hτ_par : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * degK i)))
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (_hfin_M : ∀ (a : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0}.Finite)
    (D_L : K → 𝒮(p, eW, A∞) →ₗ[A∞] 𝒮(p, eW, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, eW, A∞)) (d : Wdeg),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (M : K → Matrix (Fin N) (Fin N) (𝒮(p, eW, A∞)))
    (hM_coef : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((M a o α).coeff d).coeff m).coeff k).coeff z =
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
                (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                  b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0)
    (_hM_par : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
      (((M a o α).coeff d).coeff m) ≠ 0 →
        (oddDegree p m : ZMod 2) = p a + (deg o : ZMod 2) + (deg α : ZMod 2))
    (v : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv_supp : ∀ j l m, l.1 ∉ Wdeg → v j l m = 0)
    (V_mat : Matrix (Fin N) K (𝒮(p, eW, A∞)))
    (hV_coef : ∀ (α : Fin N) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat α j).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * deg α)) *
            b.repr ((v j (d.val, k) ν).coeff z.toNat) α
        else 0)
    (hfin_v : ∀ (a j : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    let zS : A∞ := HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1)
    let D_mat (a : K) (U : Matrix (Fin N) K RW) : Matrix (Fin N) K RW :=
      fun o j => (if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • (zS • D_L a (U o j))
    (∀ a o j d m k (z : ℤ), z < 0 → coefW ((D_mat a V_mat + M a * V_mat) o j) d m k z = 0) ∧
    (∀ a o j d m k (n : ℕ),
      coefW ((D_mat a V_mat + M a * V_mat) o j) d m k (n : ℤ) =
        sgn m (deg o) *
          b.repr ((bulkVPrime Y degK ex ch b deg B cor τ (v j) a (d.val, k) m).coeff n) o) := by
  intro RW coefW sgn zS D_mat
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let C := effectiveNumericalCurveClasses Y.structureMap
  obtain ⟨D_L', hDL'_apply, hDL'_coeff, -, -, -⟩ :=
    exists_novikovLeftDeriv (A := A∞) p eW hpos hfin_eW
  have hDL_eq : ∀ a x, D_L a x = D_L' a x := fun a x =>
    NovikovSeries.ext fun d => (hDL a x d).trans (hDL'_apply a x d).symm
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
  -- Helper: `coefW` of `zS • x` shifts `z` by `-1`.
  have hcoefW_zS : ∀ (x : RW) d m k (z : ℤ),
      coefW (zS • x) d m k z = coefW x d m k (z - 1) := by
    intro x d m k z
    dsimp only [coefW, zS]
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
    change ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) * ((x.coeff d).coeff m)).coeff k).coeff z = _
    rw [HahnSeries.coeff_single_zero_mul]
    change (LaurentPolynomial.T 1 * (((x.coeff d).coeff m).coeff k)).coeff z = _
    rw [mul_comm, LaurentPolynomial.coeff_mul_T]
  have hcoefW_unit : ∀ (u : ℤˣ) (x : RW) d m k z,
      coefW (u • x) d m k z = ((u : ℤ) : ℂ) * coefW x d m k z := by
    intro u x d m k z
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [coefW]
    · rw [Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul]
      dsimp only [coefW]
      rw [NovikovSeries.coeff_neg, SuperMvPowerSeries.coeff_neg, HahnSeries.coeff_neg,
        AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  -- Helper: `coefW` of `D_L a x`
  have hcoefW_DL : ∀ a (x : RW) d m k z,
      coefW (D_L a x) d m k z =
        ((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ) * coefW x d (m + Finsupp.single a 1) k z := by
    intro a x d m k z
    dsimp only [coefW]
    rw [hDL_eq, hDL'_coeff a degK hp x d m]
    have hint : ∀ (c : ℤ) (s : A∞), ((c : A∞) * s).coeff k = LaurentPolynomial.C (c : ℂ) * s.coeff k := by
      intro c s
      have h1 : (c : A∞) = HahnSeries.single (0 : ℤ) (LaurentPolynomial.C (c : ℂ)) := by
        rw [← map_intCast (HahnSeries.C : LaurentPolynomial ℂ →+* A∞),
          ← map_intCast (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)]
        rfl
      rw [h1, HahnSeries.coeff_single_zero_mul]
    rw [hint, LaurentPolynomial.coeff_C_mul]
  -- Helper: `coefW` of a product `X * Y` when `X` is supported at `z = 0`!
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
        superCoeff_sum, HahnSeries.coeff_sum]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun dd _ => ?_
      rw [superCoeff_mul (X.coeff dd.1) (Y'.coeff dd.2) hsq, HahnSeries.coeff_sum,
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun mm _ => ?_
      have hu_c : ∀ (u : ℤˣ) (s : A∞), ((u • s).coeff k).coeff z = ((u : ℤ) : ℂ) * (s.coeff k).coeff z := by
        intro u s
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · simp [Units.neg_smul]
      rw [hu_c, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun kk _ => ?_
      have hmul_z : (((((X.coeff dd.1).coeff mm.1).coeff kk.1) *
          (((Y'.coeff dd.2).coeff mm.2).coeff kk.2)).coeff z) =
          ((((X.coeff dd.1).coeff mm.1).coeff kk.1).coeff 0) *
          ((((Y'.coeff dd.2).coeff mm.2).coeff kk.2).coeff z) := by
        have hXeq : (((X.coeff dd.1).coeff mm.1).coeff kk.1) =
            LaurentPolynomial.C (coefW X dd.1 mm.1 kk.1 0) := by
          apply LaurentPolynomial.ext; intro z'
          rw [LaurentPolynomial.C_apply]
          by_cases hz' : z' = 0
          · subst hz'; rw [ite_eq_left rfl]
          · rw [ite_eq_right hz']; exact hXz0 dd.1 mm.1 kk.1 z' hz'
        conv_lhs => rw [hXeq, LaurentPolynomial.coeff_C_mul]
      exact hmul_z
    · rw [ite_eq_right hsq]
      dsimp only [coefW]
      rw [((X * Y').coeff d).coeff_eq_zero_of_not_oddSquarefree hsq, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  -- Helper: `coefW` of `D_mat a V_mat`
  have hDmat_neg : ∀ a o j d m k (z : ℤ), z < 0 → coefW (D_mat a V_mat o j) d m k z = 0 := by
    intro a o j d m k z hz
    dsimp only [D_mat]
    rw [hcoefW_unit, hcoefW_zS, hcoefW_DL]; dsimp only [coefW]; rw [hV_coef, ite_eq_right (c := 0 ≤ z - 1 ∧ OddSquarefree p (m + Finsupp.single a 1)) (fun h => by have := h.1; omega),
      mul_zero, mul_zero]
  have hDmat_nat : ∀ a o j d m k (n : ℕ),
      coefW (D_mat a V_mat o j) d m k (n : ℤ) =
        if OddSquarefree p m then
          sgn m (deg o) * b.repr ((bulkDerivV1 degK a (v j) (d.val, k) m).coeff n) o
        else 0 := by
    intro a o j d m k n
    by_cases hsq : OddSquarefree p m
    · rw [ite_eq_left hsq]
      cases n with
      | zero =>
        rw [bulkDerivV1_coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]
        dsimp only [D_mat]
        rw [hcoefW_unit, hcoefW_zS, hcoefW_DL]; dsimp only [coefW]; rw [hV_coef, ite_eq_right (c := 0 ≤ ((0 : ℕ) : ℤ) - 1 ∧ OddSquarefree p (m + Finsupp.single a 1)) (fun h => by have := h.1; omega),
          mul_zero, mul_zero]
      | succ n =>
        rw [bulkDerivV1_coeff_succ, map_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [D_mat]
        rw [hcoefW_unit, hcoefW_zS, hcoefW_DL]; dsimp only [coefW]; rw [hV_coef]
        have hsub1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        rw [hsub1, Int.toNat_natCast]
        by_cases hsq' : OddSquarefree p (m + Finsupp.single a 1)
        · rw [ite_eq_left (c := 0 ≤ (n : ℤ) ∧ OddSquarefree p (m + Finsupp.single a 1)) ⟨Int.natCast_nonneg n, hsq'⟩]
          have hsign_cancel :
              (((if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℂ) *
                sgn (m + Finsupp.single a 1) (deg o) = sgn m (deg o) := by
            dsimp only [sgn]
            have hodd_add : oddDegree p (m + Finsupp.single a 1) =
                oddDegree p m + (if p a = 1 then 1 else 0) := by
              rw [oddDegree_apply, oddDegree_apply,
                Finsupp.sum_add_index' (by intro i; simp)
                  (by intro i e₁ e₂; by_cases h : p i = 1 <;> simp [h]),
                Finsupp.sum_single_index (by simp)]
            rw [hodd_add, add_mul, pow_add]
            by_cases ha : p a = 1
            · rw [ite_eq_left ha, one_mul]
              by_cases ho : (deg o : ZMod 2) = 1
              · rw [ite_eq_left ⟨ha, ho⟩]
                have hodd_o : Odd (deg o) := ZMod.natCast_eq_one_iff_odd.mp ho
                rw [hodd_o.neg_one_pow]
                simp
              · rw [ite_eq_right (fun h => ho h.2)]
                have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
                have hev_o : Even (deg o) := Nat.not_odd_iff_even.mp fun hodd =>
                  ho (ZMod.natCast_eq_one_iff_odd.mpr hodd)
                rw [hev_o.neg_one_pow]
                simp
            · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]
              simp
          calc (((if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℂ) *
                (((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ) *
                  (sgn (m + Finsupp.single a 1) (deg o) * b.repr ((v j (d.val, k) (m + Finsupp.single a 1)).coeff n) o))
              = ((((if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℂ) *
                  sgn (m + Finsupp.single a 1) (deg o)) *
                (((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ) *
                  b.repr ((v j (d.val, k) (m + Finsupp.single a 1)).coeff n) o) := by ring
            _ = sgn m (deg o) *
                (((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ) *
                  b.repr ((v j (d.val, k) (m + Finsupp.single a 1)).coeff n) o) := by rw [hsign_cancel]
        · rw [ite_eq_right (c := 0 ≤ (n : ℤ) ∧ OddSquarefree p (m + Finsupp.single a 1)) (fun h => hsq' h.2), mul_zero, mul_zero]
          have hrep : ∃ i, Odd (degK i) ∧ 1 < m i + Finsupp.single a 1 i := by
            by_contra hno
            apply hsq'
            rw [hsq_iff]
            intro i hi
            by_contra hgt
            push Not at hgt
            exact hno ⟨i, hi, by simpa [Finsupp.add_apply] using hgt⟩
          rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd degK a m hrep, Int.cast_zero,
            zero_mul, mul_zero]
    · rw [ite_eq_right hsq]
      dsimp only [D_mat]
      rw [hcoefW_unit, hcoefW_zS, hcoefW_DL]
      have hrep : ∃ i, Odd (degK i) ∧ 1 < m i + Finsupp.single a 1 i := by
        have hnot : ¬ ∀ i, Odd (degK i) → m i ≤ 1 := fun h => hsq ((hsq_iff m).mpr h)
        push Not at hnot
        obtain ⟨i, hi, hlt⟩ := hnot
        exact ⟨i, hi, by omega⟩
      rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd degK a m hrep, Int.cast_zero,
        zero_mul, mul_zero]
  -- Helper: `coefW` of `M a * V_mat`
  have hMV_neg : ∀ a o j d m k (z : ℤ), z < 0 → coefW ((M a * V_mat) o j) d m k z = 0 := by
    intro a o j d m k z hz
    change coefW (∑ α : Fin N, M a o α * V_mat α j) d m k z = 0
    have hsum_c : coefW (∑ α : Fin N, M a o α * V_mat α j) d m k z =
        ∑ α : Fin N, coefW (M a o α * V_mat α j) d m k z := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_c]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [hcoefW_mul_z0 (M a o α) (V_mat α j)
      (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hM_coef, ite_eq_right (fun h => hz' h.1)])]
    split_ifs with hsq
    · refine Finset.sum_eq_zero fun dd _ => Finset.sum_eq_zero fun mm _ => ?_
      suffices (∑ kk ∈ Finset.antidiagonal (((M a o α).coeff dd.1).coeff mm.1).isPWO_support
          (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
          coefW (M a o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 z) = 0 by
        rw [this, mul_zero]
      refine Finset.sum_eq_zero fun kk _ => ?_
      dsimp only [coefW]; rw [hV_coef, ite_eq_right (fun h => by have := h.1; omega), mul_zero]
    · rfl
  refine ⟨fun a o j d m k z hz => ?_, fun a o j d m k n => ?_⟩
  · have hadd : coefW ((D_mat a V_mat + M a * V_mat) o j) d m k z =
        coefW (D_mat a V_mat o j) d m k z + coefW ((M a * V_mat) o j) d m k z := by
      dsimp only [coefW]
      rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, hDmat_neg a o j d m k z hz, hMV_neg a o j d m k z hz, add_zero]
  · have hadd : coefW ((D_mat a V_mat + M a * V_mat) o j) d m k (n : ℤ) =
        coefW (D_mat a V_mat o j) d m k (n : ℤ) + coefW ((M a * V_mat) o j) d m k (n : ℤ) := by
      dsimp only [coefW]
      rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, hDmat_nat]
    by_cases hsq : OddSquarefree p m
    swap
    · rw [ite_eq_right hsq, zero_add]
      have hrep : ∃ i, Odd (degK i) ∧ 1 < m i := by
        have hnot : ¬ ∀ i, Odd (degK i) → m i ≤ 1 := fun h => hsq ((hsq_iff m).mpr h)
        push Not at hnot; exact hnot
      rw [bulkVPrime_of_repeated Y degK ex ch b deg B cor τ (v j) a (d.val, k) m hrep,
        Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]
      change coefW (∑ α : Fin N, M a o α * V_mat α j) d m k (n : ℤ) = 0
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [((M a o α * V_mat α j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [ite_eq_left hsq]
    have hnotrep : ¬ ∃ i, Odd (degK i) ∧ 1 < m i := by
      rintro ⟨i, hi, hlt⟩; have := (hsq_iff m).mp hsq i hi; omega
    rw [bulkVPrime_of_not_repeated Y degK ex ch b deg B cor τ (v j) a (d.val, k) m hnotrep,
      Polynomial.coeff_add, map_add, Finsupp.add_apply, mul_add]
    congr 1
    -- Now prove `coefW ((M a * V_mat) o j) d m k n = sgn m (deg o) * b.repr ((bulkStarTauV ...).coeff n) o`!
    -- Parity cancellation for `(Λ₁.map (bulkDerivSign)).prod * bulkStarOddFactor = 1`
    have hcancel_odd : ∀ (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))) (P₁ : Fin N →₀ ℕ),
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
        ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod ≠ 0 →
        ((Λ₁.map fun y => ((bulkDerivSign degK a y.2 : ℤ) : ℂ)).prod) *
          (-1 : ℂ) ^ (if Odd (degK a) then
            bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ else 0) = 1 := by
      intro Λ₁ P₁ hlen hprod
      rw [bulkDerivSign_prod_list degK a Λ₁]
      by_cases ha : Odd (degK a)
      · rw [ite_eq_left ha, ite_eq_left ha, ← pow_add]
        have hsum_eq : ((bulkOddExp degK Λ₁.sum.2 : ℕ) : ZMod 2) =
            ((bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2) := by
          have hP1 : ((bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2) =
              ((P₁.toMultiset.sort (· ≤ ·)).map fun t =>
                if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0).sum := by
            have h1 := bulkOddExp_toFinsupp_countP deg (P₁.toMultiset.sort (· ≤ ·))
            have hcoe : Multiset.toFinsupp (↑(P₁.toMultiset.sort (· ≤ ·)) : Multiset (Fin N)) = P₁ := by
              rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
            rw [hcoe] at h1; rw [h1]
            have hcp : ∀ (w : List (Fin N)),
                ((w.countP fun t => decide (deg t % 2 = 1) : ℕ) : ZMod 2) =
                  (w.map fun t => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0).sum := by
              intro w; induction w with
              | nil => simp
              | cons x xs ih =>
                by_cases hx : deg x % 2 = 1 <;> simp [hx, ih, add_comm]
            exact hcp _
          rw [bulkOddExp_sum_cast, hP1]
          have hlen' : Λ₁.length = (P₁.toMultiset.sort (· ≤ ·)).length := hlen.symm
          have hmap_eq : (Λ₁.map fun y => ((bulkOddExp degK y.2 : ℕ) : ZMod 2)) =
              (P₁.toMultiset.sort (· ≤ ·)).map fun t =>
                if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0 := by
            refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 => ?_
            simp only [List.getElem_map]
            have hidx : idx < Λ₁.length := by simpa using h1
            have hli : idx < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
              rw [List.length_zip, hlen, min_self]; exact hidx
            have hmem : (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hlen' ▸ hidx)) ∈
                Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
              have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                  (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hlen' ▸ hidx)) := List.getElem_zip
              rw [← hget]; exact List.getElem_mem hli
            have hrep_ne : b.repr (τ (Λ₁[idx]'hidx).1 (Λ₁[idx]'hidx).2)
                ((P₁.toMultiset.sort (· ≤ ·))[idx]'(hlen' ▸ hidx)) ≠ 0 := by
              intro h0; exact hprod (List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, h0⟩))
            have hcomp := bulkRepr_ne_zero_component_ne_zero Y b deg hb _ _ hrep_ne
            have hiff := (hτ_par _ _ _ hcomp).trans (bulkOddExp_parity degK _)
            have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
            by_cases hodd : Odd (deg ((P₁.toMultiset.sort (· ≤ ·))[idx]'(hlen' ▸ hidx)))
            · have hdec : decide (deg ((P₁.toMultiset.sort (· ≤ ·))[idx]'(hlen' ▸ hidx)) % 2 = 1) = true :=
                decide_eq_true (Nat.odd_iff.mp hodd)
              rw [ite_eq_left hdec]; exact ZMod.natCast_eq_one_iff_odd.mpr (hiff.mp hodd)
            · have hdec : ¬ decide (deg ((P₁.toMultiset.sort (· ≤ ·))[idx]'(hlen' ▸ hidx)) % 2 = 1) = true := by
                rw [decide_eq_true_eq, ← Nat.odd_iff]; exact hodd
              rw [ite_eq_right hdec]
              rcases hz2 ((bulkOddExp degK (Λ₁[idx]'hidx).2 : ℕ) : ZMod 2) with h0 | h1'
              · exact h0
              · exact absurd (hiff.mpr (ZMod.natCast_eq_one_iff_odd.mp h1')) hodd
          rw [hmap_eq]
        have h2 : ((bulkOddExp degK Λ₁.sum.2 +
            bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2) =
            ((0 : ℕ) : ZMod 2) := by
          rw [Nat.cast_add, hsum_eq, Nat.cast_zero]
          have hz : ∀ x : ZMod 2, x + x = 0 := by decide
          exact hz _
        exact (bulkNegOnePow_eq_of_cast_eq h2).trans (pow_zero _)
      · rw [ite_eq_right ha, ite_eq_right ha, pow_zero, mul_one]
    -- Expand LHS `coefW ((M a * V_mat) o j) d m k n`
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
    -- Common summand on `ZType × Fin N`!
    let Gterm : ZType × Fin N → ℂ := fun zα =>
      let z := zα.1; let α := zα.2
      if (ex z.1, 0) + z.2.1 + z.2.2.1 + z.2.2.2.1.sum = ((d.val, k), m) ∧
          (z.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = z.2.2.2.1.length then
        sgn m (deg o) * (ch z.1 * bulkStarCoeff degK a deg z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 *
          ((z.2.2.2.1.zip (z.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
            fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
          (((fourierLeftBulkCoefficient degK a z.2.2.1.2 : ℤ) : ℂ) *
            b.repr (τ z.2.2.1.1 (z.2.2.1.2 + Finsupp.single a 1)) z.2.2.2.2.2) *
          b.repr ((v j z.2.1.1 z.2.1.2).coeff n) α *
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b z.2.2.2.2.2) (decide (deg z.2.2.2.2.2 % 2 = 1)) (b α) z.1 z.2.2.2.2.1) o)
      else 0
    have hGfin : (Function.support Gterm).Finite := by
      have hsub : Function.support Gterm ⊆
          ⋃ b0 ∈ (hfin_v a j (d.val, k) m).toFinset,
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
        have hφne : τ φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 := fun h0 =>
          right_ne_zero_of_mul (right_ne_zero_of_mul h2) (by rw [h0, map_zero, Finsupp.zero_apply])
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
        have hb0 : (dd, ψ, φ, Λ₁) ∈ (hfin_v a j (d.val, k) m).toFinset :=
          (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hφne, hΛne⟩
        exact Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ₁), hb0, (P₁, i₀, α),
          ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _⟩, rfl⟩
      exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
        (((Finset.finite_toSet _).prod Set.finite_univ).image _)).subset hsub
    -- Show RHS = `∑ᶠ zα, Gterm zα`
    have hRHS_G : sgn m (deg o) *
        b.repr ((bulkStarTauV Y degK ex ch b deg B cor τ (v j) a (d.val, k) m).coeff n) o =
        ∑ᶠ zα : ZType × Fin N, Gterm zα := by
      let Fpoly : SType → Polynomial HC := fun s =>
        if (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = ((d.val, k), m) ∧
            (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
          (ch s.1 * bulkStarCoeff degK a deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
            ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => (b.repr (τ r.1.1 r.1.2)) r.2).prod *
            (((fourierLeftBulkCoefficient degK a s.2.2.1.2 : ℤ) : ℂ) *
              (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1)) •
            Polynomial.monomial s.2.2.2.2.2.2
              (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
                ((v j s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
        else 0
      have hFfin : (Function.support Fpoly).Finite := by
        obtain ⟨Kdeg, hKdeg⟩ := ((hfin_v a j (d.val, k) m).image fun b0 => (v j b0.2.1.1 b0.2.1.2).natDegree).bddAbove
        have hsub : Function.support Fpoly ⊆
            ⋃ b0 ∈ (hfin_v a j (d.val, k) m).toFinset,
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
          have hφne : τ φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 := fun h0 =>
            right_ne_zero_of_mul (right_ne_zero_of_mul hsc) (by rw [h0, map_zero, Finsupp.zero_apply])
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
          have hb0 : (dd, ψ, φ, Λ₁) ∈ (hfin_v a j (d.val, k) m).toFinset :=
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
      rw [← hΦ, show bulkStarTauV Y degK ex ch b deg B cor τ (v j) a (d.val, k) m = ∑ᶠ s, Fpoly s from by
        rw [bulkStarTauV_def]; refine finsum_congr fun s => ?_; dsimp only [Fpoly]; convert rfl]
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
    -- Show LHS `coefW ((M a * V_mat) o j) d m k n` ALSO equals `∑ᶠ zα, Gterm zα`!
    change coefW (∑ α : Fin N, M a o α * V_mat α j) d m k (n : ℤ) = _
    have hsum_c : coefW (∑ α : Fin N, M a o α * V_mat α j) d m k (n : ℤ) =
        ∑ α : Fin N, coefW (M a o α * V_mat α j) d m k (n : ℤ) := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_c]
    -- Rewrite each `α` term as a `finsum` over `ZType`, matching `Gterm (z, α)`!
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
    rw [hcoefW_mul_z0 (M a o α) (V_mat α j)
      (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hM_coef, ite_eq_right (fun h => hz' h.1)]),
      ite_eq_left hsq]
    -- For each `(dd, mm, kk)` in the finite triple sum, expand `coefW (M a o α) dd.1 mm.1 kk.1 0` and `coefW (V_mat α j) dd.2 mm.2 kk.2 n`.
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    -- Map `(dd, mm, kk, sM)` to `z : ZType`!
    have hLHS_z : (∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            ∑ kk ∈ Finset.antidiagonal (((M a o α).coeff dd.1).coeff mm.1).isPWO_support
                (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
              coefW (M a o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
        ∑ᶠ z : ZType, Gterm (z, α) := by
      -- For fixed `dd ∈ sD`, `mm ∈ antidiagonal m`, `kk ∈ antidiagonal ...`, the inner term is `∑ᶠ sM : MType, ...`
      have hsign_swap : ∀ (μ ν : K →₀ ℕ),
          μ + ν = m →
          (oddDegree p μ : ZMod 2) = p a + (deg o : ZMod 2) + (deg α : ZMod 2) →
          (((-1 : ℤ) ^ koszulExponent p μ ν : ℤ) : ℂ) * sgn μ (deg o) * sgn ν (deg α) =
            sgn m (deg o) * (((-1 : ℤ) ^ bulkCrossExp degK ν μ : ℤ) : ℂ) *
              ((bulkDerivSign degK a ν : ℤ) : ℂ) := by
        intro μ ν hμν hpar_μ
        rw [hkoszul_eq, bulkDerivSign_eq_neg_one_pow]
        dsimp only [sgn]
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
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
        have hpa : ((if Odd (degK a) then bulkOddExp degK ν else 0 : ℕ) : ZMod 2) =
            p a * (oddDegree p ν : ZMod 2) := by
          rw [← hodd_eq ν]
          by_cases ha : Odd (degK a)
          · rw [ite_eq_left ha, (hp a).mp ha, one_mul]
          · have ha0 : p a = 0 := by
              have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
              exact (hz2 (p a)).resolve_right fun h => ha ((hp a).mpr h)
            rw [ite_eq_right ha, ha0, zero_mul, Nat.cast_zero]
        simp only [Nat.cast_add, Nat.cast_mul, hm_odd, hpa]
        have hsub : ∀ c1 c2 oμ oν pa do' dα : ZMod 2,
            c1 + c2 = oμ * oν → oμ = pa + do' + dα →
            c1 + oμ * do' + oν * dα = (oμ + oν) * do' + c2 + pa * oν := by decide
        exact hsub _ _ _ _ _ _ _ hcross hpar_μ
      -- Build the explicit `Finset` support of `fun z => Gterm (z, α)` and compare via `Finset.sum_bij` or `finsum`!
      have hGα_fin : (Function.support fun z : ZType => Gterm (z, α)).Finite :=
        (hGfin.image Prod.fst).subset fun z hz => ⟨(z, α), hz, rfl⟩
      -- Per-term parity of `sM`: any nonzero `sM`-term forces `(oddDegree p μ : ZMod 2) = p a + deg o + deg α`.
      have hpar_sM : ∀ (l₁ : Λ × ℤ) (μ : K →₀ ℕ) (dd : C) (φ : (Λ × ℤ) × (K →₀ ℕ))
          (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))) (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = (l₁, μ) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod ≠ 0 →
          b.repr (τ φ.1 (φ.2 + Finsupp.single a 1)) i₀ ≠ 0 →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 →
          (oddDegree p μ : ZMod 2) = p a + (deg o : ZMod 2) + (deg α : ZMod 2) := by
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
        have hdeg_i0 : (deg i₀ : ZMod 2) = (oddDegree p φ.2 : ZMod 2) + p a := by
          rw [hpar_zmod _ _ i₀ hrep_φ, oddDegree_apply, oddDegree_apply,
            Finsupp.sum_add_index' (by intro i; simp)
              (by intro i e₁ e₂; by_cases h : p i = 1 <;> simp [h]),
            Finsupp.sum_single_index (by simp), Nat.cast_add]
          rcases hz2 (p a) with h | h <;> simp [h]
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
        have hsolve : ∀ x y z w : ZMod 2, y = x + z + w → x = z + y + w := by decide
        exact hsolve _ _ _ _ (by rw [hwt2, hodd_μ]; ring)
      -- Rewrite each `(dd, mm, kk)` term as `∑ᶠ sM : MType, Gterm (..., α)`.
      have hterm_M : ∀ (dd : Wdeg × Wdeg) (mm : (K →₀ ℕ) × (K →₀ ℕ)) (kk : ℤ × ℤ),
          dd.1 + dd.2 = d → mm.1 + mm.2 = m → kk.1 + kk.2 = k →
          (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            (coefW (M a o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
          ∑ᶠ sM : MType,
            Gterm ((sM.1, ((dd.2.val, kk.2), mm.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α) := by
        intro dd mm kk hdd hmm hkk
        have hsq1 : OddSquarefree p mm.1 := by
          rw [hsq_iff]; intro i hi
          have := (hsq_iff m).mp hsq i hi; rw [← hmm, Finsupp.add_apply] at this; omega
        have hsq2 : OddSquarefree p mm.2 := by
          rw [hsq_iff]; intro i hi
          have := (hsq_iff m).mp hsq i hi; rw [← hmm, Finsupp.add_apply] at this; omega
        dsimp only [coefW]; rw [hM_coef, ite_eq_left ⟨rfl, hsq1⟩, hV_coef, ite_eq_left ⟨Int.natCast_nonneg n, hsq2⟩,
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
                    (((fourierLeftBulkCoefficient degK a sM.2.1.2 : ℤ) : ℂ) *
                      b.repr (τ sM.2.1.1 (sM.2.1.2 + Finsupp.single a 1)) sM.2.2.2.2) *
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
                  (((fourierLeftBulkCoefficient degK a sM.2.1.2 : ℤ) : ℂ) *
                    b.repr (τ sM.2.1.1 (sM.2.1.2 + Finsupp.single a 1)) sM.2.2.2.2) *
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
              b.repr (τ φ.1 (φ.2 + Finsupp.single a 1)) i₀ = 0 ∨
              b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                (b i₀) (decide (deg i₀ % 2 = 1)) (b α) ddC P₁) o = 0
          · rcases hzero with h0 | h0 | h0 <;> rw [h0] <;> ring
          · push Not at hzero
            obtain ⟨hprod_Λ, hrep_φ, hrep_Q⟩ := hzero
            have hpar1 := hpar_sM (dd.1.val, kk.1) mm.1 ddC φ Λ₁ P₁ i₀ hc.1 hc.2 hprod_Λ hrep_φ hrep_Q
            have hsw := hsign_swap mm.1 mm.2 hmm hpar1
            have hcan := hcancel_odd Λ₁ P₁ hc.2 hprod_Λ
            -- Combine `(-1)^(bulkCrossExp degK mm.2 mm.1) * bulkKoszulSign ((φ :: Λ₁).flatMap sort) = bulkStarSignIn`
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
            rw [bulkStarCoeff_def]
            have hcoeff_eq : bulkStarCoeff degK a deg ((dd.2.val, kk.2), mm.2) φ Λ₁ P₁ =
                bulkStarSignIn degK ((dd.2.val, kk.2), mm.2) φ Λ₁ *
                  ((bulkDerivSign degK a mm.2 : ℤ) : ℂ) := by
              rw [bulkStarCoeff_def]
              calc bulkStarSignIn degK ((dd.2.val, kk.2), mm.2) φ Λ₁ *
                    (((bulkDerivSign degK a mm.2 : ℤ) : ℂ) *
                      ((Λ₁.map fun y => ((bulkDerivSign degK a y.2 : ℤ) : ℂ)).prod)) *
                    (-1 : ℂ) ^ (if Odd (degK a) then
                      bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ else 0)
                  = bulkStarSignIn degK ((dd.2.val, kk.2), mm.2) φ Λ₁ *
                    ((bulkDerivSign degK a mm.2 : ℤ) : ℂ) *
                    (((Λ₁.map fun y => ((bulkDerivSign degK a y.2 : ℤ) : ℂ)).prod) *
                      (-1 : ℂ) ^ (if Odd (degK a) then
                        bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ else 0)) := by
                    ring
                _ = bulkStarSignIn degK ((dd.2.val, kk.2), mm.2) φ Λ₁ *
                    ((bulkDerivSign degK a mm.2 : ℤ) : ℂ) := by rw [hcan, mul_one]
            rw [← bulkStarCoeff_def, hcoeff_eq, ← hsign_in]
            calc ((((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) * sgn mm.1 (deg o) * sgn mm.2 (deg α)) *
                  b.repr ((v j (dd.2.val, kk.2) mm.2).coeff n) α *
                  (ch ddC *
                    ((bulkKoszulSign degK (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                    ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                    (((fourierLeftBulkCoefficient degK a φ.2 : ℤ) : ℂ) *
                      b.repr (τ φ.1 (φ.2 + Finsupp.single a 1)) i₀) *
                    b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                      (b i₀) (decide (deg i₀ % 2 = 1)) (b α) ddC P₁) o)
                = (sgn m (deg o) * (((-1 : ℤ) ^ bulkCrossExp degK mm.2 mm.1 : ℤ) : ℂ) *
                    ((bulkDerivSign degK a mm.2 : ℤ) : ℂ)) *
                  b.repr ((v j (dd.2.val, kk.2) mm.2).coeff n) α *
                  (ch ddC *
                    ((bulkKoszulSign degK (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                    ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                    (((fourierLeftBulkCoefficient degK a φ.2 : ℤ) : ℂ) *
                      b.repr (τ φ.1 (φ.2 + Finsupp.single a 1)) i₀) *
                    b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                      (b i₀) (decide (deg i₀ % 2 = 1)) (b α) ddC P₁) o) := by rw [hsw]
              _ = _ := by ring
        · rw [ite_eq_right hc, ite_eq_right (mt hcond_iff.mpr hc), smul_zero]
      -- Enlarge the `kk` antidiagonal Finset to cover all `ψ.1.2` from `hGα_fin.toFinset`!
      let extraK : Finset (ℤ × ℤ) := hGα_fin.toFinset.image fun z => (k - z.2.1.1.2, z.2.1.1.2)
      let Kset (dd : Wdeg × Wdeg) (mm : (K →₀ ℕ) × (K →₀ ℕ)) : Finset (ℤ × ℤ) :=
        Finset.antidiagonal (((M a o α).coeff dd.1).coeff mm.1).isPWO_support
          (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k ∪ extraK
      have hKset_sum : ∀ dd mm, ∀ kk ∈ Kset dd mm, kk.1 + kk.2 = k := by
        intro dd mm kk hkk
        rcases Finset.mem_union.mp hkk with h1 | h2
        · exact (Finset.mem_antidiagonal.mp h1).2.2
        · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h2; omega
      have hKset_eq : ∀ dd mm,
          (∑ kk ∈ Finset.antidiagonal (((M a o α).coeff dd.1).coeff mm.1).isPWO_support
              (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
            coefW (M a o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
          ∑ kk ∈ Kset dd mm,
            coefW (M a o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ) := by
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
      -- Substitute `hKset_eq` and `hterm_M`!
      have hLHS_expand : (∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
            (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
              ∑ kk ∈ Finset.antidiagonal (((M a o α).coeff dd.1).coeff mm.1).isPWO_support
                  (((V_mat α j).coeff dd.2).coeff mm.2).isPWO_support k,
                coefW (M a o α) dd.1 mm.1 kk.1 0 * coefW (V_mat α j) dd.2 mm.2 kk.2 (n : ℤ)) =
          ∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ kk ∈ Kset dd mm,
            ∑ᶠ sM : MType,
              Gterm ((sM.1, ((dd.2.val, kk.2), mm.2), sM.2.1, sM.2.2.1, sM.2.2.2.1, sM.2.2.2.2), α) := by
        refine Finset.sum_congr rfl fun dd hdd => Finset.sum_congr rfl fun mm hmm => ?_
        rw [hKset_eq dd mm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun kk hkk =>
          hterm_M dd mm kk ((Set.Finite.mem_toFinset _).mp hdd) (Finset.HasAntidiagonal.mem_antidiagonal.mp hmm)
            (hKset_sum dd mm kk hkk)
      rw [hLHS_expand]
      -- Each inner `∑ᶠ sM` is supported inside a finite set `Mfin`, and the triple `(dd, mm, kk, sM)` bijects onto `hGα_fin.toFinset`!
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
          obtain ⟨_, _, _, _, rfl⟩ := hx1
          obtain ⟨_, _, _, _, h⟩ := hx2
          exact hne (congrArg Prod.fst h).symm
        have hdisj2 : ∀ dd ∈ sD, Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal m : Set ((K →₀ ℕ) × (K →₀ ℕ)))
            (fun mm => (Kset dd mm).image fun kk => (dd, mm, kk)) := by
          intro dd _ m1 _ m2 _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1
          obtain ⟨_, _, h⟩ := hx2
          exact hne (congrArg (fun r : Triple => r.2.1) h).symm
        dsimp only [Tset]
        rw [Finset.sum_biUnion hdisj1]
        refine Finset.sum_congr rfl fun dd hdd => ?_
        rw [Finset.sum_biUnion (hdisj2 dd hdd)]
        refine Finset.sum_congr rfl fun mm _ => ?_
        rw [Finset.sum_image (fun k1 _ k2 _ h => congrArg (fun r : Triple => r.2.2) h)]
      rw [hLHS_T]
      -- Swap `∑ t ∈ Tset, ∑ᶠ sM` into a single `finsum` and identify with `∑ᶠ z, Gterm (z, α)`!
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
          exact right_ne_zero_of_mul (right_ne_zero_of_mul h2)
            (by rw [hτ_supp φ.1 _ hnot, map_zero, Finsupp.zero_apply])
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
        let d1 : Wdeg := ⟨(ex ddC).1 + φ.1.1 + Λ₁.sum.1.1,
          Wdeg.add_mem (Wdeg.add_mem (hexMem ddC) hφ_mem) hΛ_mem⟩
        let d2 : Wdeg := ⟨ψ.1.1, hψ_mem⟩
        have hd12 : d1 + d2 = d := Subtype.ext (by
          have hfst : (ex ddC).1 + ψ.1.1 + φ.1.1 + Λ₁.sum.1.1 = d.val :=
            congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hc.1
          change (ex ddC).1 + φ.1.1 + Λ₁.sum.1.1 + ψ.1.1 = d.val
          rw [← hfst]; abel)
        let m1 : K →₀ ℕ := φ.2 + Λ₁.sum.2
        let m2 : K →₀ ℕ := ψ.2
        have hm12 : m1 + m2 = m := by
          have hsnd := congrArg Prod.snd hc.1
          change φ.2 + Λ₁.sum.2 + ψ.2 = m
          have : ψ.2 + φ.2 + Λ₁.sum.2 = m := by simpa using hsnd
          rw [← this]; abel
        let t : Triple := ((d1, d2), (m1, m2), (k - ψ.1.2, ψ.1.2))
        have ht : t ∈ Tset := by
          simp only [Tset, Finset.mem_biUnion, Finset.mem_image]
          refine ⟨(d1, d2), (Set.Finite.mem_toFinset _).mpr hd12,
            (m1, m2), Finset.HasAntidiagonal.mem_antidiagonal.mpr hm12,
            (k - ψ.1.2, ψ.1.2), Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(ddC, ψ, φ, Λ₁, P₁, i₀), hz, rfl⟩), rfl⟩
        refine ⟨(t, (ddC, φ, Λ₁, P₁, i₀)), ?_, rfl⟩
        rw [hpackT_fin.mem_toFinset, Function.mem_support]
        show packT (t, (ddC, φ, Λ₁, P₁, i₀)) ≠ 0
        rw [show packT (t, (ddC, φ, Λ₁, P₁, i₀)) = Gterm ((ddC, ψ, φ, Λ₁, P₁, i₀), α) from ite_eq_left ht]
        exact hGα_fin.mem_toFinset.mp hz
      · intro p hp
        have ht : p.1 ∈ Tset := by by_contra h; exact (hpackT_fin.mem_toFinset.mp hp) (ite_eq_right h)
        exact ite_eq_left ht
    exact hLHS_z

/-- Right multiplication `V_mat * S_mat` in `RW` by a nonnegative-`z` matrix `S_mat` represents
the Koszul-signed left convolution of the scalar family `s` on the parity-homogeneous section
family `v`. This single identity applies both to chamber-scalar actions (`Aθ * C_mat`, `Φθ * C_mat`)
and to the blowup comparison image (`ΨW * M^Y_a(τY)`). -/
theorem rightConv_eq_matrix_mul
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (qK : K → ℕ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1) (hqK : ∀ i, (qK i : ZMod 2) = p i)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (v : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv_supp : ∀ i l m, l.1 ∉ Wdeg → v i l m = 0)
    (V_mat : Matrix (Fin N) K (𝒮(p, eW, A∞)))
    (hV_coef : ∀ (o : Fin N) (i : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat o i).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * deg o)) *
            b.repr ((v i (d.val, k) ν).coeff z.toNat) o
        else 0)
    (hV_hom : ∀ (o : Fin N) (i : K) (d : Wdeg) (ν : K →₀ ℕ),
      (((V_mat o i).coeff d).coeff ν) ≠ 0 →
        (oddDegree p ν : ZMod 2) = (deg o : ZMod 2) + p i)
    (s : K → K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial ℂ)
    (hs_supp : ∀ i j l m, l.1 ∉ Wdeg → s i j l m = 0)
    (S_mat : Matrix K K (𝒮(p, eW, A∞)))
    (hS_coef : ∀ (i j : K) (d : Wdeg) (u : K →₀ ℕ) (k z : ℤ),
      ((((S_mat i j).coeff d).coeff u).coeff k).coeff z =
        if 0 ≤ z ∧ OddSquarefree p u then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p u * qK i)) *
            (s i j (d.val, k) u).coeff z.toNat
        else 0) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    (∀ o j d m k (z : ℤ), z < 0 → coefW ((V_mat * S_mat) o j) d m k z = 0) ∧
    (∀ o j d m k (n : ℕ),
      coefW ((V_mat * S_mat) o j) d m k (n : ℤ) =
        if OddSquarefree p m then
          sgn m (deg o) *
            ∑ i : K, ∑ᶠ r : ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)),
              if r.1.1 + r.2.1 = (d.val, k) ∧ r.1.2 + r.2.2 = m then
                ((bulkKoszulSign degK (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                  b.repr ((((s i j r.1.1 r.1.2).map (algebraMap ℂ HY)) * v i r.2.1 r.2.2).coeff n) o
              else 0
        else 0) := by
  intro RW coefW sgn HY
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
  -- Nonnegative-`z` LaurentPolynomial multiplication formula!
  have hLP_mul_nonneg : ∀ (f g : LaurentPolynomial ℂ),
      (∀ z < 0, f.coeff z = 0) → (∀ z < 0, g.coeff z = 0) →
      (∀ z < 0, (f * g).coeff z = 0) ∧
      (∀ n : ℕ, (f * g).coeff (n : ℤ) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff (ab.1 : ℤ) * g.coeff (ab.2 : ℤ)) := by
    intro f g hf hg
    have hcoeff_mul : ∀ z : ℤ, (f * g).coeff z =
        ∑ a ∈ f.coeff.support, ∑ b' ∈ g.coeff.support, if a + b' = z then f.coeff a * g.coeff b' else 0 := by
      intro z
      rw [AddMonoidAlgebra.coeff_mul]; rfl
    constructor
    · intro z hz
      rw [hcoeff_mul]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b' hb' => ?_
      by_cases hab : a + b' = z
      · have ha0 : 0 ≤ a := by
          by_contra hlt; push Not at hlt
          exact (Finsupp.mem_support_iff.mp ha) (hf a hlt)
        have hb0 : 0 ≤ b' := by
          by_contra hlt; push Not at hlt
          exact (Finsupp.mem_support_iff.mp hb') (hg b' hlt)
        omega
      · exact ite_eq_right hab
    · intro n
      rw [hcoeff_mul]
      -- Both sides equal the sum over `a ∈ [0..n]` of `f.coeff a * g.coeff (n - a)`.
      have hsub1 : ∀ a ∈ f.coeff.support, (∑ b' ∈ g.coeff.support, if a + b' = (n : ℤ) then f.coeff a * g.coeff b' else 0) =
          if a ≤ (n : ℤ) then f.coeff a * g.coeff ((n : ℤ) - a) else 0 := by
        intro a ha
        have ha0 : 0 ≤ a := by
          by_contra hlt; push Not at hlt; exact (Finsupp.mem_support_iff.mp ha) (hf a hlt)
        by_cases hle : a ≤ (n : ℤ)
        · rw [ite_eq_left hle]
          by_cases hmem : (n : ℤ) - a ∈ g.coeff.support
          · rw [Finset.sum_eq_single ((n : ℤ) - a)]
            · rw [ite_eq_left (by omega)]
            · intro b' _ hb'; exact ite_eq_right (by omega)
            · intro hnot; exact absurd hmem hnot
          · have hg0 : g.coeff ((n : ℤ) - a) = 0 := Finsupp.notMem_support_iff.mp hmem
            rw [hg0, mul_zero]
            refine Finset.sum_eq_zero fun b' hb' => ite_eq_right fun h => ?_
            exact hmem (by convert hb'; omega)
        · rw [ite_eq_right hle]
          refine Finset.sum_eq_zero fun b' hb' => ite_eq_right fun h => ?_
          have hb0 : 0 ≤ b' := by
            by_contra hlt; push Not at hlt; exact (Finsupp.mem_support_iff.mp hb') (hg b' hlt)
          omega
      rw [Finset.sum_congr rfl hsub1]
      have hS : (∑ a ∈ f.coeff.support, if a ≤ (n : ℤ) then f.coeff a * g.coeff ((n : ℤ) - a) else 0) =
          ∑ a ∈ (Finset.range (n + 1)).image (fun k : ℕ => (k : ℤ)),
            f.coeff a * g.coeff ((n : ℤ) - a) := by
        symm
        refine (Finset.sum_subset_zero_on_sdiff (f := fun a : ℤ => f.coeff a * g.coeff ((n : ℤ) - a)) (s₁ := f.coeff.support.filter (· ≤ (n : ℤ))) ?_ ?_ ?_).symm.trans ?_
        · intro a ha
          rw [Finset.mem_filter] at ha
          have ha0 : 0 ≤ a := by
            by_contra hlt; push Not at hlt; exact (Finsupp.mem_support_iff.mp ha.1) (hf a hlt)
          refine Finset.mem_image.mpr ⟨a.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg ha0⟩
        · intro a ha
          rw [Finset.mem_sdiff, Finset.mem_filter] at ha
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha.1
          have ha'le : a' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
          have hnot : (a' : ℤ) ∉ f.coeff.support := fun hm => ha.2 ⟨hm, by omega⟩
          rw [show f.coeff (a' : ℤ) = 0 from Finsupp.notMem_support_iff.mp hnot, zero_mul]
        · intro a ha; rfl
        · rw [Finset.sum_filter]
      rw [hS, Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_bij (fun a _ => (a, n - a)) ?_ ?_ ?_ ?_
      · intro a ha; exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
      · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
      · intro ab hab
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        exact ⟨ab.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
      · intro a ha
        have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : (n : ℤ) - (a : ℤ) = ((n - a : ℕ) : ℤ) := by omega
        rw [hsub]
  -- Nonnegative-`z` `coefW` of a product `V_mat o i * S_mat i j`!
  have hprod_neg : ∀ o i j d m k (z : ℤ), z < 0 → coefW (V_mat o i * S_mat i j) d m k z = 0 := by
    intro o i j d m k z hz
    by_cases hsq : OddSquarefree p m
    · let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
      dsimp only [coefW]
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
          (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
          (fun u v huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun dd _ => ?_
      rw [superCoeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun mm _ => ?_
      have hu_c : ∀ (u : ℤˣ) (x : A∞), ((u • x).coeff k).coeff z = ((u : ℤ) : ℂ) * (x.coeff k).coeff z := by
        intro u x; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]
      rw [hu_c, HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      suffices (∑ kk ∈ Finset.antidiagonal (((V_mat o i).coeff dd.1).coeff mm.1).isPWO_support
          (((S_mat i j).coeff dd.2).coeff mm.2).isPWO_support k,
          (((((V_mat o i).coeff dd.1).coeff mm.1).coeff kk.1) *
            ((((S_mat i j).coeff dd.2).coeff mm.2).coeff kk.2)).coeff z) = 0 by
        rw [this, mul_zero]
      refine Finset.sum_eq_zero fun kk _ => ?_
      exact (hLP_mul_nonneg _ _
        (fun z' hz' => by rw [hV_coef, ite_eq_right (fun h => by have := h.1; omega)])
        (fun z' hz' => by rw [hS_coef, ite_eq_right (fun h => by have := h.1; omega)])).1 z hz
    · dsimp only [coefW]
      rw [((V_mat o i * S_mat i j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  refine ⟨fun o j d m k z hz => ?_, fun o j d m k n => ?_⟩
  · change coefW (∑ i : K, V_mat o i * S_mat i j) d m k z = 0
    dsimp only [coefW]
    rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => hprod_neg o i j d m k z hz
  · by_cases hsq : OddSquarefree p m
    swap
    · rw [ite_eq_right hsq]
      change coefW (∑ i : K, V_mat o i * S_mat i j) d m k (n : ℤ) = 0
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [((V_mat o i * S_mat i j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [ite_eq_left hsq]
    change coefW (∑ i : K, V_mat o i * S_mat i j) d m k (n : ℤ) = _
    have hsum_c : coefW (∑ i : K, V_mat o i * S_mat i j) d m k (n : ℤ) =
        ∑ i : K, coefW (V_mat o i * S_mat i j) d m k (n : ℤ) := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    -- Expand `coefW (V_mat o i * S_mat i j) d m k n`
    have hLHS : coefW (V_mat o i * S_mat i j) d m k (n : ℤ) =
        ∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            ∑ kk ∈ Finset.antidiagonal (((V_mat o i).coeff dd.1).coeff mm.1).isPWO_support
                (((S_mat i j).coeff dd.2).coeff mm.2).isPWO_support k,
              ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
                coefW (V_mat o i) dd.1 mm.1 kk.1 (ab.1 : ℤ) *
                  coefW (S_mat i j) dd.2 mm.2 kk.2 (ab.2 : ℤ) := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
          (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
          (fun u v huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun dd _ => ?_
      rw [superCoeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun mm _ => ?_
      have hu_c : ∀ (u : ℤˣ) (x : A∞), ((u • x).coeff k).coeff (n : ℤ) = ((u : ℤ) : ℂ) * (x.coeff k).coeff (n : ℤ) := by
        intro u x; rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.neg_smul]
      rw [hu_c, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun kk _ => ?_
      exact (hLP_mul_nonneg _ _
        (fun z' hz' => by rw [hV_coef, ite_eq_right (fun h => by have := h.1; omega)])
        (fun z' hz' => by rw [hS_coef, ite_eq_right (fun h => by have := h.1; omega)])).2 n
    rw [hLHS]
    -- Define the RHS summand `Rterm` on `((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ))`
    let Rterm : (((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ))) → ℂ := fun r =>
      if r.1.1 + r.2.1 = (d.val, k) ∧ r.1.2 + r.2.2 = m then
        sgn m (deg o) *
          (((bulkKoszulSign degK (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
            b.repr ((((s i j r.1.1 r.1.2).map (algebraMap ℂ HY)) * v i r.2.1 r.2.2).coeff n) o)
      else 0
    have hRHS_eq : sgn m (deg o) *
        (∑ᶠ r : ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)),
          if r.1.1 + r.2.1 = (d.val, k) ∧ r.1.2 + r.2.2 = m then
            ((bulkKoszulSign degK (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
              b.repr ((((s i j r.1.1 r.1.2).map (algebraMap ℂ HY)) * v i r.2.1 r.2.2).coeff n) o
          else 0) = ∑ᶠ r, Rterm r := by
      rw [← smul_eq_mul, smul_finsum]
      refine finsum_congr fun r => ?_
      dsimp only [Rterm]
      split_ifs <;> simp [smul_eq_mul]
    rw [hRHS_eq]
    -- Show `Function.support Rterm` is contained in the image of `(dd, mm, kk)`!
    let Triple := (Wdeg × Wdeg) × ((K →₀ ℕ) × (K →₀ ℕ)) × (ℤ × ℤ)
    let Kpair (dd : Wdeg × Wdeg) (mm : (K →₀ ℕ) × (K →₀ ℕ)) : Finset (ℤ × ℤ) :=
      Finset.antidiagonal (((V_mat o i).coeff dd.1).coeff mm.1).isPWO_support
        (((S_mat i j).coeff dd.2).coeff mm.2).isPWO_support k
    let Tset : Finset Triple :=
      sD.biUnion fun dd =>
        (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
          (Kpair dd mm).image fun kk => (dd, mm, kk)
    -- Map `Triple → ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ))`: note `r.1` is `S_mat` (`dd.2, kk.2, mm.2`) and `r.2` is `V_mat` (`dd.1, kk.1, mm.1`)!
    let enc : Triple → ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) := fun t =>
      (((t.1.2.val, t.2.2.2), t.2.1.2), ((t.1.1.val, t.2.2.1), t.2.1.1))
    have henc_inj : Function.Injective enc := by
      rintro ⟨⟨d1a, d1b⟩, ⟨m1a, m1b⟩, ⟨k1a, k1b⟩⟩ ⟨⟨d2a, d2b⟩, ⟨m2a, m2b⟩, ⟨k2a, k2b⟩⟩ h
      simp only [enc, Prod.mk.injEq] at h
      obtain ⟨⟨⟨hd2, hk2⟩, hm2⟩, ⟨⟨hd1, hk1⟩, hm1⟩⟩ := h
      rw [Subtype.ext hd1, Subtype.ext hd2, hm1, hm2, hk1, hk2]
    -- Check `Function.support Rterm ⊆ Tset.image enc`!
    have hsuppR : Function.support Rterm ⊆ ↑(Tset.image enc) := by
      rintro ⟨⟨⟨l₁, k₁⟩, u⟩, ⟨⟨l₂, k₂⟩, ν⟩⟩ hr
      rw [Function.mem_support] at hr
      dsimp only [Rterm] at hr
      have hc : (l₁, k₁) + (l₂, k₂) = (d.val, k) ∧ u + ν = m := by
        by_contra hc; exact hr (ite_eq_right hc)
      rw [ite_eq_left hc] at hr
      have hrep_ne := right_ne_zero_of_mul (right_ne_zero_of_mul hr)
      rw [Polynomial.coeff_mul, map_sum, Finsupp.finsetSum_apply] at hrep_ne
      obtain ⟨ab, -, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrep_ne
      rw [Polynomial.coeff_map, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at hab
      have hs_ne : (s i j (l₁, k₁) u).coeff ab.1 ≠ 0 := left_ne_zero_of_mul hab
      have hv_ne : b.repr ((v i (l₂, k₂) ν).coeff ab.2) o ≠ 0 := right_ne_zero_of_mul hab
      have hl1 : l₁ ∈ Wdeg := by
        by_contra hnot; exact hs_ne (by rw [hs_supp i j _ u hnot, Polynomial.coeff_zero])
      have hl2 : l₂ ∈ Wdeg := by
        by_contra hnot; exact hv_ne (by rw [hv_supp i _ ν hnot, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
      have hsq_u : OddSquarefree p u := by
        rw [hsq_iff]; intro a' ha'; have := (hsq_iff m).mp hsq a' ha'
        rw [← hc.2, Finsupp.add_apply] at this; omega
      have hsq_ν : OddSquarefree p ν := by
        rw [hsq_iff]; intro a' ha'; have := (hsq_iff m).mp hsq a' ha'
        rw [← hc.2, Finsupp.add_apply] at this; omega
      have hVne : (((V_mat o i).coeff ⟨l₂, hl2⟩).coeff ν).coeff k₂ ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun x : LaurentPolynomial ℂ => x.coeff (ab.2 : ℤ)) h0
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
        change coefW (V_mat o i) ⟨l₂, hl2⟩ ν k₂ (ab.2 : ℤ) = 0 at hc0
        dsimp only [coefW] at hc0; rw [hV_coef, ite_eq_left ⟨Int.natCast_nonneg ab.2, hsq_ν⟩, Int.toNat_natCast] at hc0
        exact hv_ne (by
          rcases mul_eq_zero.mp hc0 with hsgn0 | h
          · exact absurd hsgn0 (pow_ne_zero _ (by norm_num))
          · exact h)
      have hSne : (((S_mat i j).coeff ⟨l₁, hl1⟩).coeff u).coeff k₁ ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun x : LaurentPolynomial ℂ => x.coeff (ab.1 : ℤ)) h0
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
        change coefW (S_mat i j) ⟨l₁, hl1⟩ u k₁ (ab.1 : ℤ) = 0 at hc0
        dsimp only [coefW] at hc0; rw [hS_coef, ite_eq_left ⟨Int.natCast_nonneg ab.1, hsq_u⟩, Int.toNat_natCast] at hc0
        exact hs_ne (by
          rcases mul_eq_zero.mp hc0 with hsgn0 | h
          · exact absurd hsgn0 (pow_ne_zero _ (by norm_num))
          · exact h)
      have hd_add : (⟨l₂, hl2⟩ : Wdeg) + ⟨l₁, hl1⟩ = d := Subtype.ext (by
        have h1 : l₁ + l₂ = d.val := congrArg Prod.fst hc.1
        rw [add_comm]; exact h1)
      have hm_add : ν + u = m := by rw [add_comm]; exact hc.2
      have hk_add : k₂ + k₁ = k := by
        have h2 : k₁ + k₂ = k := congrArg Prod.snd hc.1; omega
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨((⟨l₂, hl2⟩, ⟨l₁, hl1⟩), (ν, u), (k₂, k₁)), ?_, rfl⟩)
      simp only [Tset, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨(⟨l₂, hl2⟩, ⟨l₁, hl1⟩), (Set.Finite.mem_toFinset _).mpr hd_add,
        (ν, u), Finset.HasAntidiagonal.mem_antidiagonal.mpr hm_add,
        (k₂, k₁), Finset.mem_antidiagonal.mpr ⟨(HahnSeries.mem_support _ _).mpr hVne,
          (HahnSeries.mem_support _ _).mpr hSne, hk_add⟩, rfl⟩
    -- Collapse LHS to `∑ t ∈ Tset, ...` and RHS to `∑ t ∈ Tset, Rterm (enc t)`!
    rw [finsum_eq_sum_of_support_subset Rterm hsuppR, Finset.sum_image (fun _ _ _ _ h => henc_inj h)]
    have hLHS_T : (∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            ∑ kk ∈ Kpair dd mm,
              ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
                coefW (V_mat o i) dd.1 mm.1 kk.1 (ab.1 : ℤ) *
                  coefW (S_mat i j) dd.2 mm.2 kk.2 (ab.2 : ℤ)) =
        ∑ t ∈ Tset,
          (((-1 : ℤ) ^ koszulExponent p t.2.1.1 t.2.1.2 : ℤ) : ℂ) *
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
              coefW (V_mat o i) t.1.1 t.2.1.1 t.2.2.1 (ab.1 : ℤ) *
                coefW (S_mat i j) t.1.2 t.2.1.2 t.2.2.2 (ab.2 : ℤ) := by
      have hdisj1 : Set.PairwiseDisjoint (sD : Set (Wdeg × Wdeg)) (fun dd =>
          (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm => (Kpair dd mm).image fun kk => (dd, mm, kk)) := by
        intro d1 _ d2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, h⟩ := hx2
        exact hne (congrArg Prod.fst h).symm
      have hdisj2 : ∀ dd ∈ sD, Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal m : Set ((K →₀ ℕ) × (K →₀ ℕ)))
          (fun mm => (Kpair dd mm).image fun kk => (dd, mm, kk)) := by
        intro dd _ m1 _ m2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
        exact hne (congrArg (fun r : Triple => r.2.1) h).symm
      dsimp only [Tset]
      rw [Finset.sum_biUnion hdisj1]
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [Finset.sum_biUnion (hdisj2 dd hdd)]
      refine Finset.sum_congr rfl fun mm _ => ?_
      rw [Finset.mul_sum, Finset.sum_image (fun k1 _ k2 _ h => congrArg (fun r : Triple => r.2.2) h)]
    rw [hLHS_T]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Tset, Finset.mem_biUnion, Finset.mem_image] at ht
    obtain ⟨dd, hdd, mm, hmm, kk, hkk, rfl⟩ := ht
    have hdd' : dd.1 + dd.2 = d := (Set.Finite.mem_toFinset _).mp hdd
    have hmm' : mm.1 + mm.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm
    have hkk' : kk.1 + kk.2 = k := (Finset.mem_antidiagonal.mp hkk).2.2
    have hV_supp_ne : ((V_mat o i).coeff dd.1).coeff mm.1 ≠ 0 := by
      intro h0
      have h1 := (HahnSeries.mem_support _ _).mp (Finset.mem_antidiagonal.mp hkk).1
      rw [h0, HahnSeries.coeff_zero] at h1; exact h1 rfl
    have hV_par : (oddDegree p mm.1 : ZMod 2) = (deg o : ZMod 2) + p i := hV_hom o i dd.1 mm.1 hV_supp_ne
    have hsq1 : OddSquarefree p mm.1 := by
      rw [hsq_iff]; intro a' ha'; have := (hsq_iff m).mp hsq a' ha'
      rw [← hmm', Finsupp.add_apply] at this; omega
    have hsq2 : OddSquarefree p mm.2 := by
      rw [hsq_iff]; intro a' ha'; have := (hsq_iff m).mp hsq a' ha'
      rw [← hmm', Finsupp.add_apply] at this; omega
    -- Sign identity: `(-1)^(koszulExponent p mm.1 mm.2) * sgn mm.1 (deg o) * sgn mm.2 (qK i) = sgn m (deg o) * bulkKoszulSign degK (sort mm.2 ++ sort mm.1).get`
    have hsign : (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
          sgn mm.1 (deg o) * sgn mm.2 (qK i) =
        sgn m (deg o) *
          ((bulkKoszulSign degK (mm.2.toMultiset.sort (· ≤ ·) ++ mm.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) := by
      rw [bulkKoszulSign_sort_append, hkoszul_eq]
      dsimp only [sgn]
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_one,
        ← pow_add, ← pow_add, ← pow_add]
      refine bulkNegOnePow_eq_of_cast_eq ?_
      have hcross := bulkCrossExp_cast_add degK mm.1 mm.2
      have hdiag0 : (((mm.1.sum fun a' e => if Odd (degK a') then e * mm.2 a' else 0 : ℕ) : ℕ) : ZMod 2) = 0 := by
        simp only [Finsupp.sum, Nat.cast_sum]
        refine Finset.sum_eq_zero fun a' _ => ?_
        by_cases ha' : Odd (degK a')
        · rw [ite_eq_left ha']
          have hle := (hsq_iff m).mp hsq a' ha'; rw [← hmm', Finsupp.add_apply] at hle
          have h0 : mm.1 a' * mm.2 a' = 0 := by
            by_cases h1 : mm.1 a' = 0
            · rw [h1, zero_mul]
            · have h2 : mm.2 a' = 0 := by omega
              rw [h2, mul_zero]
          rw [h0, Nat.cast_zero]
        · rw [ite_eq_right ha', Nat.cast_zero]
      rw [hdiag0, add_zero, ← hodd_eq mm.1, ← hodd_eq mm.2] at hcross
      have hm_odd : (oddDegree p m : ZMod 2) = (oddDegree p mm.1 : ZMod 2) + (oddDegree p mm.2 : ZMod 2) := by
        rw [← hmm', hodd_eq, hodd_eq, hodd_eq, bulkOddExp_add, Nat.cast_add]
      simp only [Nat.cast_add, Nat.cast_mul, hm_odd, hqK i]
      have hsub : ∀ c1 c2 o1 o2 do' pi : ZMod 2,
          c1 + c2 = o1 * o2 → o1 = do' + pi →
          c1 + o1 * do' + o2 * pi = (o1 + o2) * do' + c2 := by decide
      exact hsub _ _ _ _ _ _ hcross hV_par
    dsimp only [enc, Rterm]
    have hcond : (dd.2.val, kk.2) + (dd.1.val, kk.1) = (d.val, k) ∧ mm.2 + mm.1 = m := by
      refine ⟨Prod.ext ?_ (show kk.2 + kk.1 = k by omega), by rw [add_comm]; exact hmm'⟩
      change dd.2.val + dd.1.val = d.val
      rw [add_comm]; exact congrArg Subtype.val hdd'
    rw [ite_eq_left hcond, Polynomial.coeff_mul, map_sum, Finsupp.finsetSum_apply]
    -- Reorder antidiagonal `(a, b)` ↔ `(b, a)`
    have hswap_ab : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
          b.repr (((s i j (dd.2.val, kk.2) mm.2).map (algebraMap ℂ HY)).coeff ab.1 *
            (v i (dd.1.val, kk.1) mm.1).coeff ab.2) o) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
          (s i j (dd.2.val, kk.2) mm.2).coeff ab.2 * b.repr ((v i (dd.1.val, kk.1) mm.1).coeff ab.1) o := by
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ab : ℕ × ℕ => b.repr (((s i j (dd.2.val, kk.2) mm.2).map (algebraMap ℂ HY)).coeff ab.1 * (v i (dd.1.val, kk.1) mm.1).coeff ab.2) o)]
      refine Finset.sum_congr rfl fun ab _ => ?_
      dsimp only [Prod.swap]
      rw [Polynomial.coeff_map, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hswap_ab, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    dsimp only [coefW]; rw [hV_coef, ite_eq_left ⟨Int.natCast_nonneg ab.1, hsq1⟩, Int.toNat_natCast,
      hS_coef, ite_eq_left ⟨Int.natCast_nonneg ab.2, hsq2⟩, Int.toNat_natCast]
    calc (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
          (sgn mm.1 (deg o) * b.repr ((v i (dd.1.val, kk.1) mm.1).coeff ab.1) o *
            (sgn mm.2 (qK i) * (s i j (dd.2.val, kk.2) mm.2).coeff ab.2))
        = ((((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) * sgn mm.1 (deg o) * sgn mm.2 (qK i)) *
          ((s i j (dd.2.val, kk.2) mm.2).coeff ab.2 * b.repr ((v i (dd.1.val, kk.1) mm.1).coeff ab.1) o) := by ring
      _ = _ := by rw [hsign]; ring

/-- Chain rule for the quantum-product matrix `M_a(τ)` under loop bulk substitution `σ`:
if `σ` maps the coordinate series `τ_slice_RW` of `τ_slice` to `τ_target_RW` of `τ_target`,
then `∑ a, J_mat b a * (M_slice a).map σ = M_target b`. -/
theorem bulkStarMatrix_subst_chain
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (u : K → 𝒮(p, eW, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar_u : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, eW, A∞) →+* 𝒮(p, eW, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p eW u f (σ f))
    (D_L : K → 𝒮(p, eW, A∞) →ₗ[A∞] 𝒮(p, eW, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, eW, A∞)) (d : Wdeg),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (V : K → 𝒮(p, eW, A∞))
    (hV_coeff : ∀ i d m, ((V i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((u i).coeff d).coeff m))
    (τ_slice τ_target : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_slice_supp : ∀ l m, l.1 ∉ Wdeg → τ_slice l m = 0)
    (hτ_target_supp : ∀ l m, l.1 ∉ Wdeg → τ_target l m = 0)
    (hfin_slice : ∀ (a : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hlow_slice : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          τ_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
          (∀ y ∈ Λ₁, τ_slice y.1 y.2 ≠ 0) →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → False)
    (hfin_target : ∀ (a : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        τ_target s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τ_target y.1 y.2 ≠ 0}.Finite)
    (τ_slice_RW τ_target_RW : Fin N → 𝒮(p, eW, A∞))
    (hτ_slice_RW : ∀ t d m k z,
      ((((τ_slice_RW t).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ_slice (d.val, k) m) t else 0)
    (hτ_target_RW : ∀ t d m k z,
      ((((τ_target_RW t).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ_target (d.val, k) m) t else 0)
    (hσ_τ : ∀ t : Fin N, σ (τ_slice_RW t) = τ_target_RW t)
    (M_slice M_target : K → Matrix (Fin N) (Fin N) (𝒮(p, eW, A∞)))
    (hM_slice : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((M_slice a o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ_slice r.1.1 r.1.2) r.2).prod *
                (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                  b.repr (τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0)
    (hM_target : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((M_target a o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ_target r.1.1 r.1.2) r.2).prod *
                (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                  b.repr (τ_target s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0) :
    let RW := 𝒮(p, eW, A∞)
    let J_mat (bK a : K) : Matrix (Fin N) (Fin N) RW :=
      Matrix.diagonal fun o =>
        (if p bK + p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • D_L bK (V a)
    ∀ bK : K, ∑ a : K, J_mat bK a * (M_slice a).map σ = M_target bK := by
  intro RW J_mat bK
  let C := effectiveNumericalCurveClasses Y.structureMap
  let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
  let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
  obtain ⟨D_L', hDL'_apply, hDL'_coeff, -, -, -⟩ :=
    exists_novikovLeftDeriv (A := A∞) p eW hpos hfin_eW
  have hDL_eq : ∀ a x, D_L a x = D_L' a x := fun a x =>
    NovikovSeries.ext fun d => (hDL a x d).trans (hDL'_apply a x d).symm
  obtain ⟨V', hV'_coeff, -, hV'par, hσ_smul, hσ_par, hσ_chain⟩ :=
    loopBulkSubstitution_leftDeriv p eW hpos hfin_eW u hu hpar_u σ hσ D_L hDL
  have hV_eq : V = V' := funext fun i => NovikovSeries.ext fun d =>
    SuperMvPowerSeries.ext (funext fun m => (hV_coeff i d m).trans (hV'_coeff i d m).symm)
  subst hV_eq
  have hsq_iff : ∀ u' : K →₀ ℕ, OddSquarefree p u' ↔ ∀ i, Odd (degK i) → u' i ≤ 1 := fun u' => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  have hkoszul_eq : ∀ u' v' : K →₀ ℕ, koszulExponent p u' v' = bulkCrossExp degK u' v' := fun u' v' => by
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
  -- Entrywise ring endomorphism `twN` and `twRow (q : ℕ)` on `RW`!
  let twN : RW →+* RW :=
    { toFun := fun x =>
        { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)
          finite_lt := fun c => (x.finite_lt c).subset fun d hd =>
            ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
      map_one' := NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((1 : RW).coeff d) = (1 : RW).coeff d
        rw [NovikovSeries.coeff_one]; split_ifs <;> simp
      map_mul' := fun x y => NovikovSeries.ext fun d => by
        let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((x * y).coeff d) = _
        rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
            (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
            (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          NovikovSeries.coeff_mul_eq_sum (s := sD)
            (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
            (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          map_sum]
        refine Finset.sum_congr rfl fun q _ => map_mul _ _ _
      map_zero' := NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (0 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)) = 0
        exact map_zero _
      map_add' := fun x y => NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((x + y).coeff d) = _
        rw [NovikovSeries.coeff_add, map_add]; rfl }
  let twRow (q : ℕ) : RW →+* RW := if (q : ZMod 2) = 1 then twN else RingHom.id RW
  have htwRow_coef : ∀ (q : ℕ) (x : RW) d m k z,
      coefW (twRow q x) d m k z = sgn m q * coefW x d m k z := by
    intro q x d m k z
    dsimp only [twRow, coefW, sgn]
    by_cases hq : (q : ZMod 2) = 1
    · rw [ite_eq_left hq]
      change (((SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)).coeff m).coeff k).coeff z = _
      rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
      have hodd_q : Odd q := ZMod.natCast_eq_one_iff_odd.mp hq
      have hpow : (-1 : ℂ) ^ (oddDegree p m * q) = ((((-1 : ℤˣ) ^ oddDegree p m : ℤˣ) : ℤ) : ℂ) := by
        rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
          Int.cast_one, mul_comm, pow_mul, hodd_q.neg_one_pow]
      rw [hpow]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p m) with hu | hu <;>
        simp [hu, Units.neg_smul]
    · rw [ite_eq_right hq, RingHom.id_apply]
      have hev_q : Even q := Nat.not_odd_iff_even.mp fun ho => hq (ZMod.natCast_eq_one_iff_odd.mpr ho)
      rw [mul_comm (oddDegree p m), pow_mul, hev_q.neg_one_pow, one_pow, one_mul]
  -- `σ` commutes with `twRow q`!
  have hσ_twRow : ∀ (q : ℕ) (x : RW), σ (twRow q x) = twRow q (σ x) := by
    intro q x
    dsimp only [twRow]
    by_cases hq : (q : ZMod 2) = 1
    · rw [ite_eq_left hq]
      -- Split `x = x_even + x_odd` where `twN x_even = x_even` and `twN x_odd = -x_odd`!
      let x0 : RW :=
        { coeff := fun d =>
            ⟨fun m => if (oddDegree p m : ZMod 2) = 0 then (x.coeff d).coeff m else 0,
              fun hnsq => by rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hnsq]; split_ifs <;> rfl⟩
          finite_lt := fun c => (x.finite_lt c).subset fun d hd =>
            ⟨fun h0 => hd.1 (SuperMvPowerSeries.ext (funext fun m => by
              change (if _ then (x.coeff d).coeff m else 0) = 0; rw [h0, SuperMvPowerSeries.coeff_zero]; split_ifs <;> rfl)),
              hd.2⟩ }
      let x1 : RW :=
        { coeff := fun d =>
            ⟨fun m => if (oddDegree p m : ZMod 2) = 1 then (x.coeff d).coeff m else 0,
              fun hnsq => by rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hnsq]; split_ifs <;> rfl⟩
          finite_lt := fun c => (x.finite_lt c).subset fun d hd =>
            ⟨fun h0 => hd.1 (SuperMvPowerSeries.ext (funext fun m => by
              change (if _ then (x.coeff d).coeff m else 0) = 0; rw [h0, SuperMvPowerSeries.coeff_zero]; split_ifs <;> rfl)),
              hd.2⟩ }
      have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      have hx_split : x = x0 + x1 := NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => by
        rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add]
        show (x.coeff d).coeff m =
          (if (oddDegree p m : ZMod 2) = 0 then (x.coeff d).coeff m else 0) +
          (if (oddDegree p m : ZMod 2) = 1 then (x.coeff d).coeff m else 0)
        rcases hz2 (oddDegree p m : ZMod 2) with h | h <;> simp [h])
      have htw_fix : ∀ (y : RW) (r : ZMod 2),
          (∀ d m, (y.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = r) →
          twN y = (if r = 1 then (-1 : ℤˣ) else 1) • y := by
        intro y r hy
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
        rw [novikovSuper_coeff_units_smul]
        show (SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (y.coeff d)).coeff m = _
        rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
        by_cases h0 : (y.coeff d).coeff m = 0
        · rw [h0, smul_zero, smul_zero]
        · have hr := hy d m h0
          rcases hz2 r with rfl | rfl
          · rw [ite_eq_right (by decide), one_smul]
            have hev : Even (oddDegree p m) := Nat.not_odd_iff_even.mp fun ho =>
              zero_ne_one (hr.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho))
            rw [hev.neg_one_pow, one_smul]
          · rw [ite_eq_left rfl]
            have hodd : Odd (oddDegree p m) := ZMod.natCast_eq_one_iff_odd.mp hr
            rw [hodd.neg_one_pow]
      have hx0_par : ∀ d m, (x0.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = 0 := fun d m h => by
        by_contra hne; exact h (ite_eq_right hne)
      have hx1_par : ∀ d m, (x1.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = 1 := fun d m h => by
        by_contra hne; exact h (ite_eq_right hne)
      rw [hx_split, map_add, map_add, map_add, map_add,
        htw_fix x0 0 hx0_par, htw_fix x1 1 hx1_par,
        htw_fix (σ x0) 0 (hσ_par x0 0 hx0_par), htw_fix (σ x1) 1 (hσ_par x1 1 hx1_par),
        map_zsmul_unit, map_zsmul_unit]
    · rw [ite_eq_right hq, RingHom.id_apply, RingHom.id_apply]
  -- `twRow (deg o) (D_L bK (V a)) = (J_mat bK a) o o`!
  have htw_DV : ∀ (o : Fin N) (a : K),
      twRow (deg o) (D_L bK (V a)) =
        (if p bK + p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • D_L bK (V a) := by
    intro o a
    have hpar_DV : ∀ d m, ((D_L bK (V a)).coeff d).coeff m ≠ 0 →
        (oddDegree p m : ZMod 2) = p bK + p a := by
      intro d m hne
      rw [hDL bK (V a) d] at hne
      have hVne : ((V a).coeff d).coeff (m + Finsupp.single bK 1) ≠ 0 := by
        intro h0; apply hne
        by_cases hb : p bK = 1
        · rw [ite_eq_left hb, SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
            SuperMvPowerSeries.coeff_pderiv, h0, smul_zero, mul_zero, smul_zero]
        · rw [ite_eq_right hb, SuperMvPowerSeries.coeff_pderiv, h0, smul_zero, mul_zero]
      have hp1 := hV'par a d (m + Finsupp.single bK 1) hVne
      have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      have hadd : (oddDegree p (m + Finsupp.single bK 1) : ZMod 2) =
          (oddDegree p m : ZMod 2) + p bK := by
        rw [oddDegree_apply, oddDegree_apply,
          Finsupp.sum_add_index' (by intro i; simp)
            (by intro i e₁ e₂; by_cases h : p i = 1 <;> simp [h]),
          Finsupp.sum_single_index (by simp), Nat.cast_add]
        rcases hz2 (p bK) with h | h <;> simp [h]
      rw [hadd] at hp1
      have hsol : ∀ x y z : ZMod 2, x + y = z → x = y + z := by decide
      exact hsol _ _ _ hp1
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [novikovSuper_coeff_units_smul]
    by_cases h0 : ((D_L bK (V a)).coeff d).coeff m = 0
    · have hL0 : ((twRow (deg o) (D_L bK (V a))).coeff d).coeff m = 0 := by
        refine HahnSeries.ext (funext fun k => ?_)
        apply LaurentPolynomial.ext; intro z
        change coefW (twRow (deg o) (D_L bK (V a))) d m k z = 0
        rw [htwRow_coef]
        have hc0 : coefW (D_L bK (V a)) d m k z = 0 := by
          dsimp only [coefW]; rw [h0, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [hc0, mul_zero]
      rw [hL0, h0, smul_zero]
    · have hpm := hpar_DV d m h0
      refine HahnSeries.ext (funext fun k => ?_)
      apply LaurentPolynomial.ext; intro z
      change coefW (twRow (deg o) (D_L bK (V a))) d m k z = _
      rw [htwRow_coef]
      have hR : (((((if p bK + p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
          ((D_L bK (V a)).coeff d).coeff m)).coeff k).coeff z) =
          ((((if p bK + p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℂ)) *
          coefW (D_L bK (V a)) d m k z := by
        rcases Int.units_eq_one_or (if p bK + p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) with hu | hu <;>
          simp [hu, Units.neg_smul, coefW, Finsupp.neg_apply]
      rw [hR]
      congr 1
      dsimp only [sgn]
      by_cases ho : (deg o : ZMod 2) = 1
      · have hodd_o : Odd (deg o) := ZMod.natCast_eq_one_iff_odd.mp ho
        rw [mul_comm, pow_mul, hodd_o.neg_one_pow]
        by_cases hba : p bK + p a = 1
        · rw [ite_eq_left ⟨hba, ho⟩, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          have hodd_m : Odd (oddDegree p m) := ZMod.natCast_eq_one_iff_odd.mp (hpm.trans hba)
          exact hodd_m.neg_one_pow
        · rw [ite_eq_right (fun h => hba h.1), Units.val_one, Int.cast_one]
          have hev_m : Even (oddDegree p m) := Nat.not_odd_iff_even.mp fun ho' =>
            hba (hpm.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho'))
          exact hev_m.neg_one_pow
      · rw [ite_eq_right (fun h => ho h.2), Units.val_one, Int.cast_one]
        have hev_o : Even (deg o) := Nat.not_odd_iff_even.mp fun ho' =>
          ho (ZMod.natCast_eq_one_iff_odd.mpr ho')
        rw [mul_comm, pow_mul, hev_o.neg_one_pow, one_pow]
  -- Helper: `e_dd dd : RW` is `single ⟨(ex dd).1, hexMem dd⟩ (C (single (ex dd).2 1))`, central and fixed by `σ`!
  let e_dd (dd : C) : RW :=
    NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩
      (SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) (HahnSeries.single (ex dd).2 1))
  have hσ_edd : ∀ dd : C, σ (e_dd dd) = e_dd dd := by
    intro dd
    have h1 : e_dd dd = HahnSeries.single (ex dd).2 (1 : LaurentPolynomial ℂ) •
        NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ (1 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)) := by
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
      rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd
        rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
          SuperMvPowerSeries.coeff_C, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp
      · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
          SuperMvPowerSeries.coeff_zero, smul_zero]
    rw [h1, hσ_smul]
    congr 1
    -- `σ (single d 1) = single d 1` via `loopBulkSubstitution_iff_rowSum`!
    have hrow := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu
      (NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ (1 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)))
      (σ (NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ 1))).mp (hσ _)
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [hrow d m]
    have h0 : ∀ t : Wdeg × (K →₀ ℕ), t ≠ (⟨(ex dd).1, hexMem dd⟩, 0) →
        HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
          (((NovikovSeries.single t.1 (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
            (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) *
          ((((NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ (1 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)) : RW).coeff t.1)).coeff t.2) = 0 := by
      intro t ht
      by_cases hd : t.1 = ⟨(ex dd).1, hexMem dd⟩
      · have hm : t.2 ≠ 0 := fun h0 => ht (Prod.ext hd h0)
        rw [hd, NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_right hm, mul_zero]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, mul_zero]
    by_cases hmem : (⟨(ex dd).1, hexMem dd⟩, (0 : K →₀ ℕ)) ∈
        (novikovSuper_monomials_finite (par := p) (energy := eW) hpos hfin_eW u hu d m).toFinset
    · rw [Finset.sum_eq_single_of_mem (⟨(ex dd).1, hexMem dd⟩, (0 : K →₀ ℕ)) hmem (fun t _ ht => h0 t ht)]
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_left rfl, mul_one,
        Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one]
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd
        rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
          SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp
      · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
          SuperMvPowerSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, map_zero]
    · rw [Finset.sum_eq_zero (fun t ht => h0 t (fun heq => hmem (heq ▸ ht)))]
      have hnot : (((NovikovSeries.single (⟨(ex dd).1, hexMem dd⟩ : Wdeg)
            (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
          (List.map (fun i => u i ^ (0 : K →₀ ℕ) i) (0 : K →₀ ℕ).support.sort).prod).coeff d).coeff m) = 0 := by
        by_contra hne
        exact hmem ((Set.Finite.mem_toFinset _).mpr hne)
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one] at hnot
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd
        rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one] at hnot
        by_cases hm : m = 0
        · rw [ite_eq_left hm] at hnot; exact absurd hnot one_ne_zero
        · rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_right hm]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero]
  -- `e_dd dd` is central in `RW`!
  have he_dd_comm : ∀ (dd : C) (x : RW), x * e_dd dd = e_dd dd * x := by
    intro dd x
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    have hmulL : ((x * e_dd dd).coeff d).coeff m =
        ∑ q ∈ sD, ((x.coeff q.1 * (e_dd dd).coeff q.2)).coeff m := by
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum]
    have hmulR : ((e_dd dd * x).coeff d).coeff m =
        ∑ q ∈ sD, (((e_dd dd).coeff q.1 * x.coeff q.2)).coeff m := by
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum]
    rw [hmulL, hmulR]
    -- Reindex `sD` by `Prod.swap`!
    have hswap : ∑ q ∈ sD, (((e_dd dd).coeff q.1 * x.coeff q.2)).coeff m =
        ∑ q ∈ sD, (((e_dd dd).coeff q.2 * x.coeff q.1)).coeff m := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        exact (Set.Finite.mem_toFinset _).mpr (show q.2 + q.1 = d by rw [add_comm]; exact (Set.Finite.mem_toFinset _).mp hq)
      · intro q₁ _ q₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        exact ⟨(q.2, q.1), (Set.Finite.mem_toFinset _).mpr
          (show q.2 + q.1 = d by rw [add_comm]; exact (Set.Finite.mem_toFinset _).mp hq), rfl⟩
    rw [hswap]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq2 : q.2 = ⟨(ex dd).1, hexMem dd⟩
    · dsimp only [e_dd]
      rw [hq2, NovikovSeries.coeff_single_same]
      by_cases hsq : OddSquarefree p m
      · rw [SuperMvPowerSeries.coeff_mul _ _ hsq, SuperMvPowerSeries.coeff_mul _ _ hsq]
        simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
        rw [Finset.sum_eq_single_of_mem (m, 0) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)) (fun mm hmm hne => by
          have hm2 : mm.2 ≠ 0 := fun h0 => hne (Prod.ext (by
            have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm; rw [h0, add_zero] at h1; exact h1) h0)
          rw [SuperMvPowerSeries.coeff_C, ite_eq_right hm2, mul_zero, smul_zero])]
        rw [Finset.sum_eq_single_of_mem (0, m) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) (fun mm hmm hne => by
          have hm1 : mm.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
            have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm; rw [h0, zero_add] at h1; exact h1))
          rw [SuperMvPowerSeries.coeff_C, ite_eq_right hm1, zero_mul, smul_zero])]
        have hk0L : koszulExponent p m 0 = 0 := by
          rw [koszulExponent_apply]; simp
        have hk0R : koszulExponent p 0 m = 0 := by
          rw [koszulExponent_apply]; simp
        rw [hk0L, hk0R, pow_zero, one_smul, one_smul, SuperMvPowerSeries.coeff_C, ite_eq_left rfl, mul_comm]
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq,
          SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq]
    · dsimp only [e_dd]
      rw [NovikovSeries.coeff_single_of_ne hq2, mul_zero, zero_mul]
  -- Helper: `coefW` of `A∞`-scalar multiplication `(HahnSeries.single 0 (LaurentPolynomial.C c)) • x`.
  have hsmul_C_coefW : ∀ (c : ℂ) (x : RW) d m k z,
      coefW ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C c)) • x) d m k z =
        c * coefW x d m k z := by
    intro c x d m k z
    dsimp only [coefW]
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
    change (((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C c) *
      ((x.coeff d).coeff m)).coeff k).coeff z) = _
    rw [HahnSeries.coeff_single_zero_mul]
    exact LaurentPolynomial.coeff_C_mul c _ z
  -- Helper: `z ≠ 0` vanishing for `c • x`, `twRow`, `D_L`, `e_dd`, `V`, `J_mat`, `σ`, and products.
  have hmul_z0 : ∀ (x y : RW),
      (∀ d m k z, z ≠ 0 → coefW x d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW y d m k z = 0) →
      ∀ d m k z, z ≠ 0 → coefW (x * y) d m k z = 0 := by
    intro x y hx hy d m k z hz
    dsimp only [coefW]
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
      (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
      (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
      superCoeff_sum, HahnSeries.coeff_sum,
AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hsq : OddSquarefree p m
    · rw [SuperMvPowerSeries.coeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
      refine Finset.sum_eq_zero fun mm _ => ?_
      have hterm0 : ((((x.coeff q.1).coeff mm.1 * (y.coeff q.2).coeff mm.2).coeff k)).coeff z = 0 := by
        rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun kk _ => ?_
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun bc hbc => ?_
        by_cases hsum : ab + bc = z
        · rw [ite_eq_left hsum]
          by_cases hab0 : ab = 0
          · have hbc0 : bc ≠ 0 := by omega
            have h0 := hy q.2 mm.2 kk.2 bc hbc0
            dsimp only [coefW] at h0
            rw [h0, mul_zero]
          · have h0 := hx q.1 mm.1 kk.1 ab hab0
            dsimp only [coefW] at h0
            rw [h0, zero_mul]
        · rw [ite_eq_right hsum]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
      · rw [hu, one_smul]; exact hterm0
      · rw [hu, Units.neg_smul, one_smul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg,
          Finsupp.neg_apply, hterm0, neg_zero]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hDL_coefW : ∀ (a : K) (x : RW) d m k z,
      coefW (D_L a x) d m k z =
        ((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ) * coefW x d (m + Finsupp.single a 1) k z := by
    intro a x d m k z
    dsimp only [coefW]
    rw [hDL_eq a x, hDL'_coeff a degK hp x d m]
    have hcast : ((fourierLeftBulkCoefficient degK a m : ℤ) : A∞) =
        HahnSeries.single (0 : ℤ) (LaurentPolynomial.C ((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ)) := by
      rw [← map_intCast (HahnSeries.C : LaurentPolynomial ℂ →+* A∞),
        ← map_intCast (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)]
      rfl
    rw [hcast, HahnSeries.coeff_single_zero_mul, LaurentPolynomial.coeff_C_mul]
  have hV_z0 : ∀ (a : K) d m k z, z ≠ 0 → coefW (V a) d m k z = 0 := by
    intro a d m k z hz
    dsimp only [coefW]
    rw [hV_coeff a d m, HahnSeries.coeff_mapRingHom]
    rw [LaurentPolynomial.C_apply, ite_eq_right hz]
  have hJ_z0 : ∀ (a : K) (o : Fin N) d m k z, z ≠ 0 → coefW (J_mat bK a o o) d m k z = 0 := by
    intro a o d m k z hz
    have h1 : J_mat bK a o o = twRow (deg o) (D_L bK (V a)) := by
      dsimp only [J_mat]; rw [Matrix.diagonal_apply_eq, htw_DV]
    rw [h1, htwRow_coef, hDL_coefW, hV_z0 a d _ k z hz, mul_zero, mul_zero]
  have hσ_z0 : ∀ (f : RW),
      (∀ d m k z, z ≠ 0 → coefW f d m k z = 0) →
      ∀ d m k z, z ≠ 0 → coefW (σ f) d m k z = 0 := by
    intro f hf d m k z hz
    have hrow := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu f (σ f)).mp (hσ f) d m
    dsimp only [coefW]
    rw [hrow, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun kk _ => ?_
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun ab _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun bc _ => ?_
    by_cases hsum : ab + bc = z
    · rw [ite_eq_left hsum]
      by_cases hab0 : ab = 0
      · have hbc0 : bc ≠ 0 := by omega
        have h0 := hf t.1 t.2 kk.2 bc hbc0
        dsimp only [coefW] at h0
        rw [h0, mul_zero]
      · rw [HahnSeries.coeff_mapRingHom, LaurentPolynomial.C_apply, ite_eq_right hab0, zero_mul]
    · rw [ite_eq_right hsum]
  -- Helper: `bulkKoszulSign` of `sort m₁ ++ flatMap sort ΛL'`.
  have hcross_flatMap : ∀ (m₁ : K →₀ ℕ) (ΛL' : List ((Λ × ℤ) × (K →₀ ℕ))),
      monomialCrossCount degK (m₁.toMultiset.sort (· ≤ ·))
        (ΛL'.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
        koszulExponent p m₁ ΛL'.sum.2 := by
    intro m₁ ΛL'
    rw [hkoszul_eq]
    induction ΛL' with
    | nil =>
      simp only [List.flatMap_nil, List.sum_nil, Prod.snd_zero]
      rw [monomialCrossCount_def, bulkCrossExp_def]
      simp
    | cons y rest ih =>
      simp only [List.flatMap_cons, List.sum_cons, Prod.snd_add]
      have hcc_app : ∀ (u v₁ v₂ : List K),
          monomialCrossCount degK u (v₁ ++ v₂) =
            monomialCrossCount degK u v₁ + monomialCrossCount degK u v₂ := by
        intro u v₁ v₂
        rw [monomialCrossCount_def, monomialCrossCount_def, monomialCrossCount_def]
        induction u with
        | nil => simp
        | cons x xs ihu =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, List.countP_append, ihu]; ring
      have hce_add : ∀ (a b₁ b₂ : K →₀ ℕ),
          bulkCrossExp degK a (b₁ + b₂) = bulkCrossExp degK a b₁ + bulkCrossExp degK a b₂ := by
        intro a b₁ b₂
        rw [bulkCrossExp_def, bulkCrossExp_def, bulkCrossExp_def, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun i _ => ?_
        rw [Finsupp.sum_add_index' (by intro j; simp)
          (by intro j e₁ e₂; split_ifs <;> ring), mul_add]
      rw [hcc_app, bulkCrossList_sort_eq, ih, hce_add]
  -- Helper: `coefW` of a product of `z = 0` elements `fs : List RW` (4-part induction!).
  have hHahn_low : ∀ x : A∞, ∃ lo : ℤ, ∀ k₁ < lo, x.coeff k₁ = 0 := by
    intro x
    by_cases hs : x.support.Nonempty
    · refine ⟨(HahnSeries.isWF_support x).min hs, fun k₁ hk₁ => ?_⟩
      by_contra hne
      exact (not_lt_of_ge ((HahnSeries.isWF_support x).min_le hs ((HahnSeries.mem_support x k₁).mpr hne))) hk₁
    · refine ⟨0, fun k₁ _ => ?_⟩
      by_contra hne
      have hmem : k₁ ∈ x.support := (HahnSeries.mem_support x k₁).mpr hne
      rw [Set.not_nonempty_iff_eq_empty.mp hs] at hmem
      exact Set.notMem_empty k₁ hmem
  let elemRW (f : RW) (x : (Λ × ℤ) × (K →₀ ℕ)) : ℂ :=
    if h : x.1.1 ∈ Wdeg then coefW f ⟨x.1.1, h⟩ x.2 x.1.2 0 else 0
  have hprod_list : ∀ (fs : List RW),
      (∀ f ∈ fs, ∀ d m k z, z ≠ 0 → coefW f d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW fs.prod d m k z = 0) ∧
      (∀ (d : Wdeg) (m : K →₀ ℕ), ∃ lo : ℤ, ∀ k < lo, ∀ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
        ΛL.length = fs.length → ΛL.sum = ((d.val, k), m) →
        (∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0) → False) ∧
      (∀ (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), {ΛL : List ((Λ × ℤ) × (K →₀ ℕ)) |
        ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) ∧
        ∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0}.Finite) ∧
      (∀ d m k, OddSquarefree p m →
        coefW fs.prod d m k 0 =
          ∑ᶠ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
            if ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) then
              ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((ΛL.zip fs).map fun r => elemRW r.2 r.1).prod
            else 0) := by
    intro fs
    induction fs with
    | nil =>
      intro _
      have h1_z0 : ∀ d m k z, z ≠ 0 → coefW (1 : RW) d m k z = 0 := by
        intro d m k z hz
        dsimp only [coefW]
        rw [NovikovSeries.coeff_one]
        by_cases hd : d = 0
        · rw [ite_eq_left hd, SuperMvPowerSeries.coeff_one]
          by_cases hm : m = 0
          · rw [ite_eq_left hm, HahnSeries.coeff_one]
            by_cases hk : k = 0
            · rw [ite_eq_left hk]
              change (1 : LaurentPolynomial ℂ).coeff z = 0
              rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)]
              rw [LaurentPolynomial.C_apply, ite_eq_right hz]
            · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [ite_eq_right hd, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      refine ⟨h1_z0, ?_, ?_, ?_⟩
      · intro d m
        refine ⟨0, fun k hk ΛL hlen hsum _ => ?_⟩
        cases ΛL with
        | nil =>
          simp only [List.sum_nil] at hsum
          have hk0 : (0 : ℤ) = k := congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hsum
          omega
        | cons _ _ => simp at hlen
      · intro d m k
        exact (Set.finite_singleton ([] : List ((Λ × ℤ) × (K →₀ ℕ)))).subset fun ΛL hΛ => by
          cases ΛL with
          | nil => exact Set.mem_singleton _
          | cons _ _ => exact absurd hΛ.1 (by simp)
      · intro d m k _
        rw [List.prod_nil]
        rw [finsum_eq_single _ ([] : List ((Λ × ℤ) × (K →₀ ℕ)))
          (fun ΛL hne => ite_eq_right (fun h => hne (List.eq_nil_of_length_eq_zero h.1)))]
        simp only [List.length_nil, List.sum_nil, List.zip_nil_left,
          List.map_nil, List.prod_nil, true_and, mul_one]
        have hnil : bulkKoszulSign degK
            ((List.flatMap (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) []).get) = 1 :=
          bulkKoszulSign_empty degK _
        rw [hnil, Int.cast_one]
        dsimp only [coefW]
        rw [NovikovSeries.coeff_one]
        by_cases hd : d = 0
        · subst hd
          rw [ite_eq_left rfl, SuperMvPowerSeries.coeff_one]
          by_cases hm : m = 0
          · subst hm
            rw [ite_eq_left rfl, HahnSeries.coeff_one]
            by_cases hk : k = 0
            · subst hk
              have h00 : (0 : (Λ × ℤ) × (K →₀ ℕ)) = ((↑(0 : Wdeg), 0), 0) := rfl
              rw [ite_eq_left (c := (0 : ℤ) = 0) rfl, ite_eq_left h00]
              rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ),
                LaurentPolynomial.C_apply, ite_eq_left rfl]
            · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
                ite_eq_right (fun h => hk (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) h).symm)]
          · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
              ite_eq_right (fun h => hm (congrArg Prod.snd h).symm)]
        · rw [ite_eq_right hd, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
            ite_eq_right (fun h => hd (Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) h).symm))]
    | cons f rest ih =>
      intro hfs_z0
      have hf_z0 : ∀ d m k z, z ≠ 0 → coefW f d m k z = 0 := hfs_z0 f (List.mem_cons_self ..)
      obtain ⟨hrest_z0, hrest_low, hrest_fin, hrest_eq⟩ :=
        ih (fun g hg => hfs_z0 g (List.mem_cons_of_mem f hg))
      have hprod_z0 : ∀ d m k z, z ≠ 0 → coefW (f :: rest).prod d m k z = 0 := by
        rw [List.prod_cons]; exact hmul_z0 f rest.prod hf_z0 hrest_z0
      -- Helper: any `ΛL'` with `∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0` has `ΛL'.sum.1.1 ∈ Wdeg`.
      have hsum_mem : ∀ (L : List ((Λ × ℤ) × (K →₀ ℕ))) (gs : List RW),
          L.length = gs.length → (∀ r ∈ L.zip gs, elemRW r.2 r.1 ≠ 0) → L.sum.1.1 ∈ Wdeg := by
        intro L gs
        induction L generalizing gs with
        | nil => intro _ _; exact Wdeg.zero_mem
        | cons x xs ihL =>
          cases gs with
          | nil => intro hlen; simp at hlen
          | cons g gs' =>
            intro hlen hne
            have hx : elemRW g x ≠ 0 := hne (x, g) (by simp)
            have hx_mem : x.1.1 ∈ Wdeg := by
              by_contra hnm; exact hx (dite_eq_right hnm)
            have hxs_mem : xs.sum.1.1 ∈ Wdeg := ihL gs' (by simpa using hlen)
              (fun r hr => hne r (by simp [hr]))
            simp only [List.sum_cons, Prod.fst_add]
            exact Wdeg.add_mem hx_mem hxs_mem
      -- Lower bound for `f` at `(d₁, m₁)`:
      have hf_low : ∀ (d₁ : Wdeg) (m₁ : K →₀ ℕ), ∃ lo : ℤ, ∀ k₁ < lo,
          (((f.coeff d₁).coeff m₁).coeff k₁) = 0 := fun d₁ m₁ => hHahn_low ((f.coeff d₁).coeff m₁)
      -- Part (b): lower bound for `f :: rest`.
      have hcons_low : ∀ (d : Wdeg) (m : K →₀ ℕ), ∃ lo : ℤ, ∀ k < lo, ∀ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
          ΛL.length = (f :: rest).length → ΛL.sum = ((d.val, k), m) →
          (∀ r ∈ ΛL.zip (f :: rest), elemRW r.2 r.1 ≠ 0) → False := by
        intro d m
        let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
        let lo1 (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ := (hf_low d₁ m₁).choose
        let lo2 (d₂ : Wdeg) (m₂ : K →₀ ℕ) : ℤ := (hrest_low d₂ m₂).choose
        let P := sD ×ˢ Finset.HasAntidiagonal.antidiagonal m
        let lo : ℤ := if hP : P.Nonempty then P.inf' hP (fun q => lo1 q.1.1 q.2.1 + lo2 q.1.2 q.2.2) else 0
        refine ⟨lo, fun k hk ΛL hlen hsum hne => ?_⟩
        cases ΛL with
        | nil => simp at hlen
        | cons x ΛL' =>
          have hlen' : ΛL'.length = rest.length := by simpa using hlen
          have hx_ne : elemRW f x ≠ 0 := hne (x, f) (by simp)
          have hrest_ne : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0 :=
            fun r hr => hne r (by simp [hr])
          have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx_ne (dite_eq_right hnm)
          have hrest_mem : ΛL'.sum.1.1 ∈ Wdeg := hsum_mem ΛL' rest hlen' hrest_ne
          have hdd : (⟨x.1.1, hx_mem⟩ : Wdeg) + ⟨ΛL'.sum.1.1, hrest_mem⟩ = d :=
            Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hsum)
          have hmm : x.2 + ΛL'.sum.2 = m := congrArg Prod.snd hsum
          have hkk : x.1.2 + ΛL'.sum.1.2 = k := by simpa [List.sum_cons] using congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hsum
          have hqP : ((⟨x.1.1, hx_mem⟩, ⟨ΛL'.sum.1.1, hrest_mem⟩), (x.2, ΛL'.sum.2)) ∈ P :=
            Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hdd, Finset.HasAntidiagonal.mem_antidiagonal.mpr hmm⟩
          have hlo_le : lo ≤ lo1 ⟨x.1.1, hx_mem⟩ x.2 + lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 := by
            dsimp only [lo]
            rw [dite_eq_left ⟨_, hqP⟩]
            exact Finset.inf'_le (f := fun q : (Wdeg × Wdeg) × ((K →₀ ℕ) × (K →₀ ℕ)) =>
              lo1 q.1.1 q.2.1 + lo2 q.1.2 q.2.2) hqP
          have hge1 : lo1 ⟨x.1.1, hx_mem⟩ x.2 ≤ x.1.2 := by
            by_contra hlt
            dsimp only [lo1] at hlt
            have h0 := (hf_low ⟨x.1.1, hx_mem⟩ x.2).choose_spec x.1.2 (by omega)
            apply hx_ne
            dsimp only [elemRW]; rw [dite_eq_left hx_mem]
            dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hge2 : lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 ≤ ΛL'.sum.1.2 := by
            by_contra hlt
            dsimp only [lo2] at hlt
            exact (hrest_low ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2).choose_spec ΛL'.sum.1.2 (by omega)
              ΛL' hlen' (Prod.ext (Prod.ext rfl rfl) rfl) hrest_ne
          omega
      -- Part (c): finiteness for `f :: rest`.
      have hcons_fin : ∀ (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), {ΛL : List ((Λ × ℤ) × (K →₀ ℕ)) |
          ΛL.length = (f :: rest).length ∧ ΛL.sum = ((d.val, k), m) ∧
          ∀ r ∈ ΛL.zip (f :: rest), elemRW r.2 r.1 ≠ 0}.Finite := by
        intro d m k
        let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
        let lo1 (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ := (hf_low d₁ m₁).choose
        let lo2 (d₂ : Wdeg) (m₂ : K →₀ ℕ) : ℤ := (hrest_low d₂ m₂).choose
        let Sbig : Finset (List ((Λ × ℤ) × (K →₀ ℕ))) :=
          sD.biUnion fun dd => (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
            (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
              (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL'
        refine Sbig.finite_toSet.subset fun ΛL hΛ => ?_
        cases ΛL with
        | nil => exact absurd hΛ.1 (by simp)
        | cons x ΛL' =>
          have hlen' : ΛL'.length = rest.length := by simpa using hΛ.1
          have hx_ne : elemRW f x ≠ 0 := hΛ.2.2 (x, f) (by simp)
          have hrest_ne : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0 :=
            fun r hr => hΛ.2.2 r (by simp [hr])
          have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx_ne (dite_eq_right hnm)
          have hrest_mem : ΛL'.sum.1.1 ∈ Wdeg := hsum_mem ΛL' rest hlen' hrest_ne
          have hdd : (⟨x.1.1, hx_mem⟩ : Wdeg) + ⟨ΛL'.sum.1.1, hrest_mem⟩ = d :=
            Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hΛ.2.1)
          have hmm : x.2 + ΛL'.sum.2 = m := congrArg Prod.snd hΛ.2.1
          have hkk : x.1.2 + ΛL'.sum.1.2 = k := by simpa [List.sum_cons] using congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hΛ.2.1
          have hge1 : lo1 ⟨x.1.1, hx_mem⟩ x.2 ≤ x.1.2 := by
            by_contra hlt
            dsimp only [lo1] at hlt
            have h0 := (hf_low ⟨x.1.1, hx_mem⟩ x.2).choose_spec x.1.2 (by omega)
            apply hx_ne; dsimp only [elemRW]; rw [dite_eq_left hx_mem]
            dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hge2 : lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 ≤ ΛL'.sum.1.2 := by
            by_contra hlt
            dsimp only [lo2] at hlt
            exact (hrest_low ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2).choose_spec ΛL'.sum.1.2 (by omega)
              ΛL' hlen' (Prod.ext (Prod.ext rfl rfl) rfl) hrest_ne
          refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(⟨x.1.1, hx_mem⟩, ⟨ΛL'.sum.1.1, hrest_mem⟩),
            (Set.Finite.mem_toFinset _).mpr hdd, Finset.mem_biUnion.mpr ⟨(x.2, ΛL'.sum.2),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr hmm, Finset.mem_biUnion.mpr ⟨x.1.2,
            Finset.mem_Icc.mpr ⟨hge1, by dsimp only; omega⟩, Finset.mem_image.mpr ⟨ΛL', ?_, by cases x with | mk x1 x2 => cases x1; rfl⟩⟩⟩⟩)
          refine (Set.Finite.mem_toFinset _).mpr ⟨hlen', ?_, hrest_ne⟩
          have hsum' : ΛL'.sum = ((ΛL'.sum.1.1, k - x.1.2), ΛL'.sum.2) := by
            refine Prod.ext (Prod.ext rfl (by dsimp only; omega)) rfl
          exact hsum'
      -- Part (d): exact `coefW` formula for `(f :: rest).prod`.
      refine ⟨hprod_z0, hcons_low, hcons_fin, fun d m k hsq => ?_⟩
      rw [List.prod_cons]
      let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
      let lo1 (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ := (hf_low d₁ m₁).choose
      let lo2 (d₂ : Wdeg) (m₂ : K →₀ ℕ) : ℤ := (hrest_low d₂ m₂).choose
      -- Expand `coefW (f * rest.prod) d m k 0`.
      have hLHS : coefW (f * rest.prod) d m k 0 =
          ∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
            (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
              ∑ k₁ ∈ Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2),
                coefW f dd.1 mm.1 k₁ 0 * coefW rest.prod dd.2 mm.2 (k - k₁) 0 := by
        dsimp only [coefW]
        rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
          (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
          (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          superCoeff_sum, HahnSeries.coeff_sum,
          AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun dd _ => ?_
        rw [SuperMvPowerSeries.coeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
        refine Finset.sum_congr rfl fun mm hmm => ?_
        have hsq2 : OddSquarefree p mm.2 := by
          rw [hsq_iff]; intro a' ha'; have hle := (hsq_iff m).mp hsq a' ha'
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hmm, Finsupp.add_apply] at hle; omega
        have hunit : (((((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) •
            (((f.coeff dd.1).coeff mm.1) * ((rest.prod.coeff dd.2).coeff mm.2))).coeff k)).coeff 0 =
            (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            (((((f.coeff dd.1).coeff mm.1) * ((rest.prod.coeff dd.2).coeff mm.2)).coeff k)).coeff 0 := by
          have hcast : (((((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2 : ℤˣ) : ℤ) : ℂ)) =
              (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) := by
            rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          rw [← hcast]
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
          · rw [hu, one_smul, Units.val_one, Int.cast_one, one_mul]
          · rw [hu, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, neg_mul, one_mul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
        rw [hunit]
        congr 1
        rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        -- Each Laurent polynomial product at `z = 0` is just `(coeff 0) * (coeff 0)` since both vanish for `z ≠ 0`!
        have hmul0 : ∀ k₁ k₂ : ℤ,
            ((((f.coeff dd.1).coeff mm.1).coeff k₁ * ((rest.prod.coeff dd.2).coeff mm.2).coeff k₂)).coeff 0 =
              coefW f dd.1 mm.1 k₁ 0 * coefW rest.prod dd.2 mm.2 k₂ 0 := by
          intro k₁ k₂
          rw [AddMonoidAlgebra.coeff_mul]
          have hsupp1 : ∀ a ∈ (((f.coeff dd.1).coeff mm.1).coeff k₁).coeff.support, a = 0 := by
            intro a ha; by_contra ha0; exact Finsupp.mem_support_iff.mp ha (hf_z0 dd.1 mm.1 k₁ a ha0)
          have hsupp2 : ∀ b ∈ (((rest.prod.coeff dd.2).coeff mm.2).coeff k₂).coeff.support, b = 0 := by
            intro b hb; by_contra hb0; exact Finsupp.mem_support_iff.mp hb (hrest_z0 dd.2 mm.2 k₂ b hb0)
          rw [Finsupp.sum, Finset.sum_eq_single (0 : ℤ)
            (fun a ha ha0 => absurd (hsupp1 a ha) ha0)
            (fun h0 => by
              have hc0 : (((f.coeff dd.1).coeff mm.1).coeff k₁).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
              rw [hc0]; simp)]
          rw [Finsupp.sum, Finset.sum_eq_single (0 : ℤ)
            (fun b hb hb0 => absurd (hsupp2 b hb) hb0)
            (fun h0 => by
              have hc0 : (((rest.prod.coeff dd.2).coeff mm.2).coeff k₂).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
              rw [hc0]; simp)]
          simp [coefW]
        simp_rw [hmul0]
        -- Reindex `addAntidiagonal` to `Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)`!
        symm
        refine Finset.sum_bij_ne_zero (fun k₁ _ _ => (k₁, k - k₁)) ?_ ?_ ?_ (fun _ _ _ => rfl)
        · intro k₁ _ hne
          have hf_ne : coefW f dd.1 mm.1 k₁ 0 ≠ 0 := left_ne_zero_of_mul hne
          have hr_ne : coefW rest.prod dd.2 mm.2 (k - k₁) 0 ≠ 0 := right_ne_zero_of_mul hne
          refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, by omega⟩
          · exact (HahnSeries.mem_support _ _).mpr fun h0 => hf_ne (by dsimp only [coefW]; rw [h0]; rfl)
          · exact (HahnSeries.mem_support _ _).mpr fun h0 => hr_ne (by dsimp only [coefW]; rw [h0]; rfl)
        · intro k₁ _ _ k₁' _ _ h; exact congrArg Prod.fst h
        · intro kk hkk hne
          have h12 : kk.1 + kk.2 = k := (Finset.mem_antidiagonal.mp hkk).2.2
          have hf_ne : coefW f dd.1 mm.1 kk.1 0 ≠ 0 := left_ne_zero_of_mul hne
          have hr_ne : coefW rest.prod dd.2 mm.2 kk.2 0 ≠ 0 := right_ne_zero_of_mul hne
          have hge1 : lo1 dd.1 mm.1 ≤ kk.1 := by
            by_contra hlt
            dsimp only [lo1] at hlt
            have h0 := (hf_low dd.1 mm.1).choose_spec kk.1 (by omega)
            exact hf_ne (by dsimp only [coefW]; rw [h0]; rfl)
          have hge2 : lo2 dd.2 mm.2 ≤ kk.2 := by
            by_contra hlt
            apply hr_ne
            rw [hrest_eq dd.2 mm.2 kk.2 hsq2]
            refine finsum_eq_zero_of_forall_eq_zero fun ΛL' => ?_
            by_cases hcond : ΛL'.length = rest.length ∧ ΛL'.sum = ((dd.2.val, kk.2), mm.2)
            · rw [ite_eq_left hcond]
              by_cases hall : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0
              · dsimp only [lo2] at hlt
                exact absurd ((hrest_low dd.2 mm.2).choose_spec kk.2 (by omega) ΛL' hcond.1 hcond.2 hall) id
              · push Not at hall
                obtain ⟨r, hr, hr0⟩ := hall
                rw [List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, hr0⟩), mul_zero]
            · rw [ite_eq_right hcond]
          refine ⟨kk.1, Finset.mem_Icc.mpr ⟨hge1, by omega⟩, ?_, Prod.ext rfl (by omega)⟩
          have : k - kk.1 = kk.2 := by omega
          rw [this]; exact hne
      rw [hLHS]
      -- Expand `coefW rest.prod` using `hrest_eq` and `finsum_eq_sum_of_support_subset`!
      let Sbig : Finset (List ((Λ × ℤ) × (K →₀ ℕ))) :=
        sD.biUnion fun dd => (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
          (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
            (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL'
      let Rterm (ΛL : List ((Λ × ℤ) × (K →₀ ℕ))) : ℂ :=
        if ΛL.length = (f :: rest).length ∧ ΛL.sum = ((d.val, k), m) then
          ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((ΛL.zip (f :: rest)).map fun r => elemRW r.2 r.1).prod
        else 0
      have hsuppR : Function.support Rterm ⊆ (Sbig : Set _) := by
        intro ΛL hΛ
        rw [Function.mem_support] at hΛ
        have hcond : ΛL.length = (f :: rest).length ∧ ΛL.sum = ((d.val, k), m) := by
          by_contra hc; exact hΛ (ite_eq_right hc)
        have hall : ∀ r ∈ ΛL.zip (f :: rest), elemRW r.2 r.1 ≠ 0 := by
          intro r hr h0; apply hΛ; dsimp only [Rterm]
          rw [ite_eq_left hcond, List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩), mul_zero]
        cases ΛL with
        | nil => exact absurd hcond.1 (by simp)
        | cons x ΛL' =>
          have hlen' : ΛL'.length = rest.length := by simpa using hcond.1
          have hx_ne : elemRW f x ≠ 0 := hall (x, f) (by simp)
          have hrest_ne : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0 :=
            fun r hr => hall r (by simp [hr])
          have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx_ne (dite_eq_right hnm)
          have hrest_mem : ΛL'.sum.1.1 ∈ Wdeg := hsum_mem ΛL' rest hlen' hrest_ne
          have hdd : (⟨x.1.1, hx_mem⟩ : Wdeg) + ⟨ΛL'.sum.1.1, hrest_mem⟩ = d :=
            Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hcond.2)
          have hmm : x.2 + ΛL'.sum.2 = m := congrArg Prod.snd hcond.2
          have hkk : x.1.2 + ΛL'.sum.1.2 = k := by simpa [List.sum_cons] using congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hcond.2
          have hge1 : lo1 ⟨x.1.1, hx_mem⟩ x.2 ≤ x.1.2 := by
            by_contra hlt
            dsimp only [lo1] at hlt
            have h0 := (hf_low ⟨x.1.1, hx_mem⟩ x.2).choose_spec x.1.2 (by omega)
            apply hx_ne; dsimp only [elemRW]; rw [dite_eq_left hx_mem]
            dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hge2 : lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 ≤ ΛL'.sum.1.2 := by
            by_contra hlt
            dsimp only [lo2] at hlt
            exact (hrest_low ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2).choose_spec ΛL'.sum.1.2 (by omega)
              ΛL' hlen' (Prod.ext (Prod.ext rfl rfl) rfl) hrest_ne
          refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(⟨x.1.1, hx_mem⟩, ⟨ΛL'.sum.1.1, hrest_mem⟩),
            (Set.Finite.mem_toFinset _).mpr hdd, Finset.mem_biUnion.mpr ⟨(x.2, ΛL'.sum.2),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr hmm, Finset.mem_biUnion.mpr ⟨x.1.2,
            Finset.mem_Icc.mpr ⟨hge1, by dsimp only; omega⟩, Finset.mem_image.mpr ⟨ΛL',
            (Set.Finite.mem_toFinset _).mpr ⟨hlen', Prod.ext (Prod.ext rfl (by dsimp only; omega)) rfl, hrest_ne⟩,
            by cases x with | mk x1 x2 => cases x1; rfl⟩⟩⟩⟩)
      change _ = ∑ᶠ ΛL, Rterm ΛL
      rw [finsum_eq_sum_of_support_subset Rterm hsuppR]
      -- Disjointness of the 3-level biUnion `Sbig`!
      have hd1 : Set.PairwiseDisjoint (sD : Set (Wdeg × Wdeg)) (fun dd =>
          (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
            (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
              (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL') := by
        intro d1 _ d2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ΛL h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
        obtain ⟨_, _, _, _, _, _, h⟩ := h2
        have hhd := congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) (List.cons.inj h).1
        have hd1eq : d2.1 = d1.1 := Subtype.ext hhd
        have hsum1 := (Set.Finite.mem_toFinset _).mp ‹d1 ∈ sD›
        have hsum2 := (Set.Finite.mem_toFinset _).mp ‹d2 ∈ sD›
        have hd2eq : d2.2 = d1.2 := Subtype.ext (by
          have h1' : d1.1.val + d1.2.val = d.val := congrArg Subtype.val hsum1
          have h2' : d2.1.val + d2.2.val = d.val := congrArg Subtype.val hsum2
          rw [Subtype.ext_iff.mp hd1eq] at h2'
          exact add_left_cancel (h2'.trans h1'.symm))
        exact hne (Prod.ext hd1eq.symm hd2eq.symm)
      have hd2 : ∀ dd ∈ sD, Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal m : Set ((K →₀ ℕ) × (K →₀ ℕ)))
          (fun mm => (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
            (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL') := by
        intro dd _ m1 hm1 m2 hm2 hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ΛL h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h⟩ := h2
        have hm1eq : m2.1 = m1.1 := congrArg Prod.snd (List.cons.inj h).1
        have hm2eq : m2.2 = m1.2 := by
          have s1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm1; have s2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm2
          rw [hm1eq] at s2; exact add_left_cancel (s2.trans s1.symm)
        exact hne (Prod.ext hm1eq.symm hm2eq.symm)
      have hd3 : ∀ dd ∈ sD, ∀ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
          Set.PairwiseDisjoint (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2) : Set ℤ)
            (fun k₁ => (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL') := by
        intro dd _ mm _ k1 _ k2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ΛL h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
        exact hne (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) (List.cons.inj h).1).symm
      dsimp only [Sbig]
      rw [Finset.sum_biUnion hd1]
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [Finset.sum_biUnion (hd2 dd hdd)]
      refine Finset.sum_congr rfl fun mm hmm => ?_
      have hsq2 : OddSquarefree p mm.2 := by
        rw [hsq_iff]; intro a' ha'; have hle := (hsq_iff m).mp hsq a' ha'
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hmm, Finsupp.add_apply] at hle; omega
      rw [Finset.sum_biUnion (hd3 dd hdd mm hmm), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [hrest_eq dd.2 mm.2 (k - k₁) hsq2]
      rw [finsum_eq_sum_of_support_subset _ (s := (hrest_fin dd.2 mm.2 (k - k₁)).toFinset) (fun ΛL' hΛ' => by
        rw [Function.mem_support] at hΛ'
        have hcond : ΛL'.length = rest.length ∧ ΛL'.sum = ((dd.2.val, k - k₁), mm.2) := by
          by_contra hc; exact hΛ' (ite_eq_right hc)
        refine (Set.Finite.mem_toFinset _).mpr ⟨hcond.1, hcond.2, fun r hr h0 => hΛ' ?_⟩
        rw [ite_eq_left hcond, List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩), mul_zero])]
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ΛL' hΛ' => ?_
      obtain ⟨hlen', hsum', _⟩ := (Set.Finite.mem_toFinset _).mp hΛ'
      have hcond1 : ΛL'.length = rest.length ∧ ΛL'.sum = ((dd.2.val, k - k₁), mm.2) := ⟨hlen', hsum'⟩
      have hcond2 : (((dd.1.val, k₁), mm.1) :: ΛL').length = (f :: rest).length ∧
          (((dd.1.val, k₁), mm.1) :: ΛL').sum = ((d.val, k), m) := by
        refine ⟨by simp [hlen'], ?_⟩
        rw [List.sum_cons, hsum']
        refine Prod.ext (Prod.ext ?_ (show k₁ + (k - k₁) = k by omega)) (Finset.HasAntidiagonal.mem_antidiagonal.mp hmm)
        exact congrArg Subtype.val ((Set.Finite.mem_toFinset _).mp hdd)
      dsimp only [Rterm]
      rw [ite_eq_left hcond1, ite_eq_left hcond2]
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons]
      have hflat : bulkKoszulSign degK
          ((List.flatMap (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) (((dd.1.val, k₁), mm.1) :: ΛL')).get) =
          bulkKoszulSign degK
            (((mm.1.toMultiset.sort (· ≤ ·)) ++
              List.flatMap (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) ΛL').get) := rfl
      rw [hflat, bulkKoszulSign_append_get, bulkKoszulSign_sort_get, one_mul, hcross_flatMap, hsum']
      have helem_f : elemRW f ((dd.1.val, k₁), mm.1) = coefW f dd.1 mm.1 k₁ 0 := by
        dsimp only [elemRW]; rw [dite_eq_left dd.1.2]
      rw [helem_f, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
  -- Helper: `coefW` of `e_dd dd * fs.prod` at `z = 0`.
  have hedd_mul_coefW : ∀ (dd : C) (x : RW),
      (∀ d m k z, z ≠ 0 → coefW x d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW (e_dd dd * x) d m k z = 0) ∧
      (∀ d m k,
        coefW (e_dd dd * x) d m k 0 =
          if h : d.val - (ex dd).1 ∈ Wdeg then coefW x ⟨d.val - (ex dd).1, h⟩ m (k - (ex dd).2) 0 else 0) := by
    intro dd x hx_z0
    have hedd_z0 : ∀ d m k z, z ≠ 0 → coefW (e_dd dd) d m k z = 0 := by
      intro d m k z hz
      dsimp only [coefW, e_dd]
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd; rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C]
        by_cases hm : m = 0
        · subst hm; rw [ite_eq_left rfl, HahnSeries.coeff_single]
          by_cases hk : k = (ex dd).2
          · rw [ite_eq_left hk]
            rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ), LaurentPolynomial.C_apply, ite_eq_right hz]
          · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
          HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine ⟨hmul_z0 (e_dd dd) x hedd_z0 hx_z0, fun d m k => ?_⟩
    dsimp only [coefW]
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
      (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
      (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
      superCoeff_sum, HahnSeries.coeff_sum,
AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hsub : d.val - (ex dd).1 ∈ Wdeg
    · rw [dite_eq_left hsub]
      let d₂ : Wdeg := ⟨d.val - (ex dd).1, hsub⟩
      have hd_eq : (⟨(ex dd).1, hexMem dd⟩ : Wdeg) + d₂ = d := Subtype.ext (add_sub_cancel _ _)
      rw [Finset.sum_eq_single_of_mem (⟨(ex dd).1, hexMem dd⟩, d₂)
        ((Set.Finite.mem_toFinset _).mpr hd_eq) (fun q hq hne => by
          have hq1 : q.1 ≠ ⟨(ex dd).1, hexMem dd⟩ := fun h1 => hne (Prod.ext h1 (Subtype.ext (by
            have hs : q.1.val + q.2.val = d.val := congrArg Subtype.val ((Set.Finite.mem_toFinset _).mp hq)
            rw [h1] at hs; exact eq_sub_of_add_eq' hs)))
          dsimp only [e_dd]
          rw [NovikovSeries.coeff_single_of_ne hq1, zero_mul, SuperMvPowerSeries.coeff_zero,
            HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])]
      dsimp only [e_dd]
      rw [NovikovSeries.coeff_single_same]
      by_cases hsq : OddSquarefree p m
      · rw [SuperMvPowerSeries.coeff_mul _ _ hsq]
        simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
        rw [Finset.sum_eq_single_of_mem (0, m) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))
          (fun mm hmm hne => by
            have hm1 : mm.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
              have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm; rw [h0, zero_add] at h1; exact h1))
            rw [SuperMvPowerSeries.coeff_C, ite_eq_right hm1, zero_mul, smul_zero])]
        have hk0 : koszulExponent p 0 m = 0 := by rw [koszulExponent_apply]; simp
        rw [hk0, pow_zero, one_smul, SuperMvPowerSeries.coeff_C, ite_eq_left rfl]
        have hsingle : (HahnSeries.single (ex dd).2 (1 : LaurentPolynomial ℂ) * ((x.coeff d₂).coeff m)).coeff k =
            ((x.coeff d₂).coeff m).coeff (k - (ex dd).2) := by
          have hk' : k = (k - (ex dd).2) + (ex dd).2 := (sub_add_cancel _ _).symm
          conv_lhs => rw [hk']
          rw [HahnSeries.coeff_single_mul_add, one_mul]
        rw [hsingle]
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq, HahnSeries.coeff_zero,
          AddMonoidAlgebra.coeff_zero, (x.coeff d₂).coeff_eq_zero_of_not_oddSquarefree hsq,
          HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [dite_eq_right hsub]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq1 : q.1 ≠ ⟨(ex dd).1, hexMem dd⟩ := fun h1 => hsub (by
        have hs : q.1.val + q.2.val = d.val := congrArg Subtype.val ((Set.Finite.mem_toFinset _).mp hq)
        rw [h1] at hs
        have h2 : d.val - (ex dd).1 = q.2.val := (eq_sub_of_add_eq' hs).symm
        rw [h2]; exact q.2.2)
      dsimp only [e_dd]
      rw [NovikovSeries.coeff_single_of_ne hq1, zero_mul, SuperMvPowerSeries.coeff_zero,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  -- Helper: `HahnSeries` multiplication congruence.
  have hHahn_mul_congr : ∀ (x y₁ y₂ : A∞) (lo k₀ : ℤ),
      (∀ k₁ < lo, x.coeff k₁ = 0) →
      (∀ k₂ ≤ k₀ - lo, y₁.coeff k₂ = y₂.coeff k₂) →
      (x * y₁).coeff k₀ = (x * y₂).coeff k₀ := by
    intro x y₁ y₂ lo k₀ hx hy
    have hsub : (x * (y₁ - y₂)).coeff k₀ = 0 := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have h12 : ab.1 + ab.2 = k₀ := (Finset.mem_antidiagonal.mp hab).2.2
      by_cases hlt : ab.1 < lo
      · rw [hx ab.1 hlt, zero_mul]
      · rw [HahnSeries.coeff_sub, hy ab.2 (by omega), sub_self, mul_zero]
    rw [mul_sub, HahnSeries.coeff_sub, sub_eq_zero] at hsub
    exact hsub
  -- Unified builder `termRW` and its coefficient formula for any `(τ, τ_RW)`.
  let termRW (τ_RW : Fin N → RW) (a : K) (o α : Fin N) (q : C × (Fin N →₀ ℕ) × Fin N) : RW :=
    (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C
      (ch q.1 * b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
        (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o))) •
      twRow (deg o) (e_dd q.1 * (D_L a (τ_RW q.2.2) *
        ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_RW).prod))
  have htermRW_z0 : ∀ (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (τ_RW : Fin N → RW),
      (∀ t d m k z, coefW (τ_RW t) d m k z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ (d.val, k) m) t else 0) →
      ∀ (a : K) (o α : Fin N) (q : C × (Fin N →₀ ℕ) × Fin N) d m k z, z ≠ 0 →
        coefW (termRW τ_RW a o α q) d m k z = 0 := by
    intro τ τ_RW hτ_RW a o α q d m k z hz
    dsimp only [termRW]
    rw [hsmul_C_coefW, htwRow_coef]
    have hτ_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (τ_RW t) d' m' k' z' = 0 := fun t d' m' k' z' hz' => by
      rw [hτ_RW, ite_eq_right (fun h => hz' h.1)]
    have hfs_z0 : ∀ g ∈ D_L a (τ_RW q.2.2) :: (q.2.1.toMultiset.sort (· ≤ ·)).map τ_RW,
        ∀ d' m' k' z', z' ≠ 0 → coefW g d' m' k' z' = 0 := by
      intro g hg d' m' k' z' hz'
      rcases List.mem_cons.mp hg with rfl | hg'
      · rw [hDL_coefW, hτ_z0 q.2.2 d' _ k' z' hz', mul_zero]
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
        exact hτ_z0 t d' m' k' z' hz'
    have hprod_z0 := (hprod_list _ hfs_z0).1
    have h0 := (hedd_mul_coefW q.1 _ hprod_z0).1 d m k z hz
    rw [List.prod_cons] at h0
    rw [h0, mul_zero, mul_zero]
  have htermRW_sum_eq : ∀ (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (τ_RW : Fin N → RW)
      (_ : ∀ l m, l.1 ∉ Wdeg → τ l m = 0)
      (_ : ∀ t d m k z, coefW (τ_RW t) d m k z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ (d.val, k) m) t else 0)
      (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ) (_ : OddSquarefree p m)
      (hfin_τ : {s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = ((d.val, k), m) ∧
        τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0}.Finite)
      (S : Finset (C × (Fin N →₀ ℕ) × Fin N))
      (hS_cover : ∀ (dd : C) (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
        (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
        τ φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
        (∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0) →
        b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → (dd, P₁, i₀) ∈ S),
      coefW (∑ q ∈ S, termRW τ_RW a o α q) d m k 0 =
        sgn m (deg o) *
          ∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
            if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
              ch s.1 *
              ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
              (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
              b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
            else 0 := by
    intro τ τ_RW hτ_supp hτ_RW a o α d m k hsq hfin_τ S hS_cover
    have hτ_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (τ_RW t) d' m' k' z' = 0 := fun t d' m' k' z' hz' => by
      rw [hτ_RW, ite_eq_right (fun h => hz' h.1)]
    -- First compute `coefW (termRW τ_RW a o α q) d m k 0` for a single `q = (dd, P₁, i₀)`.
    have hsingle_q : ∀ q : C × (Fin N →₀ ℕ) × Fin N,
        coefW (termRW τ_RW a o α q) d m k 0 =
          sgn m (deg o) *
            ∑ᶠ p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)),
              if (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧
                  (q.2.1.toMultiset.sort (· ≤ ·)).length = p'.2.length then
                ch q.1 *
                ((bulkKoszulSign degK (((p'.1 :: p'.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                (((fourierLeftBulkCoefficient degK a p'.1.2 : ℤ) : ℂ) *
                  b.repr (τ p'.1.1 (p'.1.2 + Finsupp.single a 1)) q.2.2) *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o
              else 0 := by
      intro q
      let L := q.2.1.toMultiset.sort (· ≤ ·)
      let fs : List RW := D_L a (τ_RW q.2.2) :: L.map τ_RW
      have hfs_z0 : ∀ g ∈ fs, ∀ d' m' k' z', z' ≠ 0 → coefW g d' m' k' z' = 0 := by
        intro g hg d' m' k' z' hz'
        rcases List.mem_cons.mp hg with rfl | hg'
        · rw [hDL_coefW, hτ_z0 q.2.2 d' _ k' z' hz', mul_zero]
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'
          exact hτ_z0 t d' m' k' z' hz'
      obtain ⟨hprod_z0, -, hprod_fin, hprod_eq⟩ := hprod_list fs hfs_z0
      dsimp only [termRW]
      rw [hsmul_C_coefW, htwRow_coef, ← List.prod_cons, (hedd_mul_coefW q.1 fs.prod hprod_z0).2]
      -- Helper: any `p'` with `(ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m)` and nonzero `τ` has `d.val - (ex q.1).1 ∈ Wdeg`.
      have hmem_W : ∀ (p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ))),
          (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) →
          p'.1.1.1 ∈ Wdeg → (∀ y ∈ p'.2, y.1.1 ∈ Wdeg) → d.val - (ex q.1).1 ∈ Wdeg := by
        intro p' hsum h1 h2
        have hsum2 : p'.2.sum.1.1 ∈ Wdeg := by
          have haux : ∀ L : List ((Λ × ℤ) × (K →₀ ℕ)), (∀ y ∈ L, y.1.1 ∈ Wdeg) → L.sum.1.1 ∈ Wdeg := by
            intro L
            induction L with
            | nil => intro _; exact Wdeg.zero_mem
            | cons y ys ihy =>
              intro hL; simp only [List.sum_cons, Prod.fst_add]
              exact Wdeg.add_mem (hL y (List.mem_cons_self ..)) (ihy fun z hz => hL z (List.mem_cons_of_mem y hz))
          exact haux p'.2 h2
        have hadd : (ex q.1).1 + (p'.1.1.1 + p'.2.sum.1.1) = d.val := by
          have h := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
          simpa [add_assoc] using h
        rw [show d.val - (ex q.1).1 = p'.1.1.1 + p'.2.sum.1.1 from (eq_sub_of_add_eq' hadd).symm]
        exact Wdeg.add_mem h1 hsum2
      by_cases hsub : d.val - (ex q.1).1 ∈ Wdeg
      · rw [dite_eq_left hsub, hprod_eq ⟨d.val - (ex q.1).1, hsub⟩ m (k - (ex q.1).2) hsq]
        rw [mul_left_comm]
        congr 1
        rw [← smul_eq_mul, smul_finsum]
        -- Reindex `ΛL = p'.1 :: p'.2` via `finsum_eq_finsum_comp_of_support`!
        let cQ : ℂ := ch q.1 * b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o
        have hre : (∑ᶠ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
            cQ • (if ΛL.length = fs.length ∧ ΛL.sum = ((d.val - (ex q.1).1, k - (ex q.1).2), m) then
              ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((ΛL.zip fs).map fun r => elemRW r.2 r.1).prod
            else 0)) =
            ∑ᶠ p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)),
              cQ • (if (p'.1 :: p'.2).length = fs.length ∧
                  (p'.1 :: p'.2).sum = ((d.val - (ex q.1).1, k - (ex q.1).2), m) then
                ((bulkKoszulSign degK (((p'.1 :: p'.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  (((p'.1 :: p'.2).zip fs).map fun r => elemRW r.2 r.1).prod
              else 0) := by
          refine finsum_eq_finsum_comp_of_support
            (fun p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) => p'.1 :: p'.2)
            (fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2) _ ?_
          intro ΛL hΛ
          cases ΛL with
          | nil =>
            exfalso; apply hΛ
            have hne : (0 : ℕ) ≠ fs.length := by simp [fs]
            rw [ite_eq_right (fun h => hne h.1), smul_zero]
          | cons x xs => exact ⟨(x, xs), rfl⟩
        rw [hre]
        refine finsum_congr fun p' => ?_
        have hcond_iff : ((p'.1 :: p'.2).length = fs.length ∧
            (p'.1 :: p'.2).sum = ((d.val - (ex q.1).1, k - (ex q.1).2), m)) ↔
            ((ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧ L.length = p'.2.length) := by
          simp only [List.length_cons, List.sum_cons, fs, List.length_map]
          constructor
          · rintro ⟨hlen, hsum⟩
            refine ⟨?_, by omega⟩
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
              change p'.1.1.1 + p'.2.sum.1.1 = d.val - (ex q.1).1 at h1
              change (ex q.1).1 + p'.1.1.1 + p'.2.sum.1.1 = d.val
              rw [add_assoc, h1, add_sub_cancel]
            · have h2 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.2) hsum
              change p'.1.1.2 + p'.2.sum.1.2 = k - (ex q.1).2 at h2
              change (ex q.1).2 + p'.1.1.2 + p'.2.sum.1.2 = k
              omega
            · have h3 := congrArg Prod.snd hsum
              change 0 + p'.1.2 + p'.2.sum.2 = m
              rw [zero_add]; exact h3
          · rintro ⟨hsum, hlen⟩
            refine ⟨by omega, ?_⟩
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
              change p'.1.1.1 + p'.2.sum.1.1 = d.val - (ex q.1).1
              exact eq_sub_of_add_eq' (by simpa [add_assoc] using h1)
            · have h2 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.2) hsum
              change (ex q.1).2 + p'.1.1.2 + p'.2.sum.1.2 = k at h2
              change p'.1.1.2 + p'.2.sum.1.2 = k - (ex q.1).2
              omega
            · have h3 := congrArg Prod.snd hsum
              change p'.1.2 + p'.2.sum.2 = m
              simpa using h3
        by_cases hc : (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧ L.length = p'.2.length
        · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc, smul_eq_mul]
          -- Evaluate `elemRW` on `p'.1` and `p'.2` using `hsq`!
          have hm_sum : p'.1.2 + p'.2.sum.2 = m := by
            have h3 := congrArg Prod.snd hc.1; simpa using h3
          have hsq1 : OddSquarefree p p'.1.2 := by
            rw [hsq_iff]; intro i hi; have hle := (hsq_iff m).mp hsq i hi
            rw [← hm_sum, Finsupp.add_apply] at hle; omega
          have hsq_mem : ∀ y ∈ p'.2, OddSquarefree p y.2 := by
            intro y hy
            have hle_sum : ∀ (ys : List ((Λ × ℤ) × (K →₀ ℕ))) (i : K), y ∈ ys → y.2 i ≤ ys.sum.2 i := by
              intro ys i
              induction ys with
              | nil => intro h; simp at h
              | cons z zs ihz =>
                intro h; simp only [List.sum_cons, Prod.snd_add, Finsupp.add_apply]
                rcases List.mem_cons.mp h with rfl | h'
                · omega
                · have := ihz h'; omega
            rw [hsq_iff]; intro i hi; have hle := (hsq_iff m).mp hsq i hi
            have hle2 := hle_sum p'.2 i hy
            rw [← hm_sum, Finsupp.add_apply] at hle; omega
          have he1 : elemRW (D_L a (τ_RW q.2.2)) p'.1 =
              ((fourierLeftBulkCoefficient degK a p'.1.2 : ℤ) : ℂ) *
                b.repr (τ p'.1.1 (p'.1.2 + Finsupp.single a 1)) q.2.2 := by
            dsimp only [elemRW]
            by_cases h1W : p'.1.1.1 ∈ Wdeg
            · rw [dite_eq_left h1W, hDL_coefW, hτ_RW]
              by_cases hsq_a : OddSquarefree p (p'.1.2 + Finsupp.single a 1)
              · rw [ite_eq_left ⟨rfl, hsq_a⟩]
              · rw [ite_eq_right (fun h => hsq_a h.2), mul_zero]
                have hex : ∃ i, Odd (degK i) ∧ 1 < p'.1.2 i + Finsupp.single a 1 i := by
                  by_contra hno; apply hsq_a
                  rw [hsq_iff]; intro i hi
                  rw [Finsupp.add_apply]
                  by_contra hgt; exact hno ⟨i, hi, by omega⟩
                rw [fourierLeftBulkCoefficient_def, ite_eq_left hex, Int.cast_zero, zero_mul]
            · rw [dite_eq_right h1W, hτ_supp p'.1.1 _ h1W, map_zero, Finsupp.zero_apply, mul_zero]
          have he2 : ((p'.2.zip (L.map τ_RW)).map fun r => elemRW r.2 r.1).prod =
              ((p'.2.zip L).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod := by
            have hzip : ∀ (ys : List ((Λ × ℤ) × (K →₀ ℕ))) (Ls : List (Fin N)),
                (ys.zip (Ls.map τ_RW)).map (fun r => elemRW r.2 r.1) =
                (ys.zip Ls).map (fun r => elemRW (τ_RW r.2) r.1) := by
              intro ys
              induction ys with
              | nil => intro _; simp
              | cons y ys ihy =>
                intro Ls
                cases Ls with
                | nil => simp
                | cons t ts => simp [ihy ts]
            rw [hzip p'.2 L]
            congr 1
            refine List.map_congr_left fun r hr => ?_
            have hr1 : r.1 ∈ p'.2 := List.of_mem_zip hr |>.1
            dsimp only [elemRW]
            by_cases hrW : r.1.1.1 ∈ Wdeg
            · rw [dite_eq_left hrW, hτ_RW, ite_eq_left ⟨rfl, hsq_mem r.1 hr1⟩]
            · rw [dite_eq_right hrW, hτ_supp r.1.1 _ hrW, map_zero, Finsupp.zero_apply]
          simp only [fs, List.zip_cons_cons, List.map_cons, List.prod_cons]
          rw [he1, he2]
          dsimp only [cQ, L]
          ring
        · rw [ite_eq_right (fun h => hc (hcond_iff.mp h)), ite_eq_right hc, smul_zero]
      · rw [dite_eq_right hsub, mul_zero, mul_zero]
        symm
        rw [show sgn m (deg o) * _ = 0 from by
          rw [finsum_eq_zero_of_forall_eq_zero fun p' => ?_, mul_zero]
          by_cases hc : (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧
              (q.2.1.toMultiset.sort (· ≤ ·)).length = p'.2.length
          · rw [ite_eq_left hc]
            by_cases h1W : p'.1.1.1 ∈ Wdeg
            · by_cases h2W : ∀ y ∈ p'.2, y.1.1 ∈ Wdeg
              · exact absurd (hmem_W p' hc.1 h1W h2W) hsub
              · push Not at h2W
                obtain ⟨y, hy, hyW⟩ := h2W
                obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
                have hlen_lt : i.val < (p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·))).length := by
                  rw [List.length_zip, hc.2, min_self]; exact i.isLt
                have hmem_z : (p'.2.get i, (q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
                    p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·)) := by
                  rw [List.mem_iff_get]
                  exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
                have hz0 : b.repr (τ (p'.2.get i).1 (p'.2.get i).2)
                    ((q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
                  rw [hτ_supp _ _ hyW, map_zero, Finsupp.zero_apply]
                rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
            · rw [hτ_supp p'.1.1 _ h1W, map_zero, Finsupp.zero_apply, mul_zero, mul_zero, zero_mul]
          · rw [ite_eq_right hc]]
    -- Sum `hsingle_q` over `q ∈ S` and combine into the single `finsum` over `s`!
    have hsum_coefW : coefW (∑ q ∈ S, termRW τ_RW a o α q) d m k 0 =
        ∑ q ∈ S, coefW (termRW τ_RW a o α q) d m k 0 := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_coefW]
    simp_rw [hsingle_q]
    rw [← Finset.mul_sum]
    congr 1
    let Ffull (s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N) : ℂ :=
      if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
          (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
        ch s.1 *
        ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
        ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
        (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
          b.repr (τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
        b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
      else 0
    let Sfull : Finset (C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N) :=
      S.biUnion fun q => (hfin_τ.toFinset.filter fun u => u.1 = q.1).image fun u =>
        (q.1, u.2.1, u.2.2, q.2.1, q.2.2)
    have hsupp_full : Function.support Ffull ⊆ (Sfull : Set _) := by
      intro s hs
      rw [Function.mem_support] at hs
      have hc : (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
          (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length := by
        by_contra hc; exact hs (ite_eq_right hc)
      have h1ne : τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 := fun h0 => hs (by
        dsimp only [Ffull]; rw [ite_eq_left hc, h0, map_zero, Finsupp.zero_apply, mul_zero,
          mul_zero, zero_mul])
      have h2ne : ∀ y ∈ s.2.2.1, τ y.1 y.2 ≠ 0 := by
        intro y hy h0; apply hs
        dsimp only [Ffull]; rw [ite_eq_left hc]
        obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
        have hlen_lt : i.val < (s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip, hc.2, min_self]; exact i.isLt
        have hmem_z : (s.2.2.1.get i, (s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
            s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·)) := by
          rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
        have hz0 : b.repr (τ (s.2.2.1.get i).1 (s.2.2.1.get i).2)
            ((s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
      have hbne : b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o ≠ 0 := fun h0 => hs (by
        dsimp only [Ffull]; rw [ite_eq_left hc, h0, mul_zero])
      have hqS : (s.1, s.2.2.2.1, s.2.2.2.2) ∈ S := hS_cover s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hc.1 hc.2 h1ne h2ne hbne
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(s.1, s.2.2.2.1, s.2.2.2.2), hqS,
        Finset.mem_image.mpr ⟨(s.1, s.2.1, s.2.2.1), Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc.1, h1ne, h2ne⟩, rfl⟩, rfl⟩⟩)
    change _ = ∑ᶠ s, Ffull s
    rw [finsum_eq_sum_of_support_subset Ffull hsupp_full]
    have hdisjS : Set.PairwiseDisjoint (S : Set (C × (Fin N →₀ ℕ) × Fin N)) (fun q =>
        (hfin_τ.toFinset.filter fun u => u.1 = q.1).image fun u => (q.1, u.2.1, u.2.2, q.2.1, q.2.2)) := by
      intro q1 _ q2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
      exact hne (Prod.ext (congrArg Prod.fst h).symm
        (Prod.ext (congrArg (fun x => x.2.2.2.1) h).symm (congrArg (fun x => x.2.2.2.2) h).symm))
    dsimp only [Sfull]
    rw [Finset.sum_biUnion hdisjS]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image (fun u1 hu1 u2 hu2 h => Prod.ext
      ((Finset.mem_filter.mp hu1).2.trans (Finset.mem_filter.mp hu2).2.symm)
      (Prod.ext (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2.1) h)))]
    let Pset : Finset (((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ))) :=
      (hfin_τ.toFinset.filter fun u => u.1 = q.1).image fun u => (u.2.1, u.2.2)
    have hsupp_q : Function.support (fun p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) =>
        Ffull (q.1, p'.1, p'.2, q.2.1, q.2.2)) ⊆ (Pset : Set _) := by
      intro p' hp'
      rw [Function.mem_support] at hp'
      have hc : (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧
          (q.2.1.toMultiset.sort (· ≤ ·)).length = p'.2.length := by
        by_contra hc; exact hp' (ite_eq_right hc)
      have h1ne : τ p'.1.1 (p'.1.2 + Finsupp.single a 1) ≠ 0 := fun h0 => hp' (by
        dsimp only [Ffull]; rw [ite_eq_left hc, h0, map_zero, Finsupp.zero_apply, mul_zero,
          mul_zero, zero_mul])
      have h2ne : ∀ y ∈ p'.2, τ y.1 y.2 ≠ 0 := by
        intro y hy h0; apply hp'
        dsimp only [Ffull]; rw [ite_eq_left hc]
        obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
        have hlen_lt : i.val < (p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip, hc.2, min_self]; exact i.isLt
        have hmem_z : (p'.2.get i, (q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
            p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·)) := by
          rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
        have hz0 : b.repr (τ (p'.2.get i).1 (p'.2.get i).2)
            ((q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(q.1, p'.1, p'.2),
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc.1, h1ne, h2ne⟩, rfl⟩, rfl⟩)
    change ∑ᶠ p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)), Ffull (q.1, p'.1, p'.2, q.2.1, q.2.2) = _
    rw [finsum_eq_sum_of_support_subset _ hsupp_q,
      Finset.sum_image (fun u1 hu1 u2 hu2 h => Prod.ext
        ((Finset.mem_filter.mp hu1).2.trans (Finset.mem_filter.mp hu2).2.symm)
        (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))]
  -- NOW PROVE THE MATRIX IDENTITY ENTRYWISE AND COEFFICIENTWISE!
  ext o α d m k z
  change coefW ((∑ a : K, J_mat bK a * (M_slice a).map σ) o α) d m k z =
    coefW (M_target bK o α) d m k z
  have hmat_entry : (∑ a : K, J_mat bK a * (M_slice a).map σ) o α =
      ∑ a : K, J_mat bK a o o * σ (M_slice a o α) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [J_mat]
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.diagonal_apply_eq]
  rw [hmat_entry]
  -- Case 1: `¬ (z = 0 ∧ OddSquarefree p m)` -> both sides are `0`!
  by_cases hzm : z = 0 ∧ OddSquarefree p m
  · obtain ⟨rfl, hsq⟩ := hzm
    -- Build the finite truncation set `S_fin` covering both `M_target bK o α` at `(d, m, k)` and
    -- `M_slice a o α` on the full finite box read by `J_mat bK a o o * σ(·)`!
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    let Nset (d₂ : Wdeg) (m₂ : K →₀ ℕ) : Finset (Wdeg × (K →₀ ℕ)) :=
      (novikovSuper_monomials_finite (par := p) (energy := eW) hpos hfin_eW u hu d₂ m₂).toFinset
    let loJ (a : K) (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ :=
      (hHahn_low (((J_mat bK a o o).coeff d₁).coeff m₁)).choose
    let wA (d₂ : Wdeg) (m₂ : K →₀ ℕ) (t : Wdeg × (K →₀ ℕ)) : A∞ :=
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((NovikovSeries.single t.1 (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
          (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d₂).coeff m₂)
    let loW (d₂ : Wdeg) (m₂ : K →₀ ℕ) (t : Wdeg × (K →₀ ℕ)) : ℤ :=
      (hHahn_low (wA d₂ m₂ t)).choose
    let loS (a : K) (t : Wdeg × (K →₀ ℕ)) : ℤ := (hlow_slice a o α t.1 t.2).choose
    let targetFin : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      (hfin_target bK (d.val, k) m).toFinset.biUnion fun s =>
        ((Finset.univ : Finset (Fin N)).finsupp (fun _ => Finset.range (s.2.2.length + 1))).biUnion fun P₁ =>
          Finset.univ.image fun i₀ => (s.1, P₁, i₀)
    let sliceFin (a : K) (d' : Wdeg) (m' : K →₀ ℕ) (k' : ℤ) : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      (hfin_slice a (d'.val, k') m').toFinset.biUnion fun s =>
        ((Finset.univ : Finset (Fin N)).finsupp (fun _ => Finset.range (s.2.2.length + 1))).biUnion fun P₁ =>
          Finset.univ.image fun i₀ => (s.1, P₁, i₀)
    let S_fin : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      targetFin ∪ (Finset.univ : Finset K).biUnion fun a => sD.biUnion fun dd =>
        (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm => (Nset dd.2 mm.2).biUnion fun t =>
          (Finset.Icc (loS a t) (k - loJ a dd.1 mm.1 - loW dd.2 mm.2 t)).biUnion fun k₃ =>
            sliceFin a t.1 t.2 k₃
    let M_trunc_slice (a : K) : RW := ∑ q ∈ S_fin, termRW τ_slice_RW a o α q
    let M_trunc_target : RW := ∑ q ∈ S_fin, termRW τ_target_RW bK o α q
    -- Step A: Exact algebraic identity in `RW`: `∑ a, J_mat bK a o o * σ (M_trunc_slice a) = M_trunc_target`!
    have halg : ∑ a : K, J_mat bK a o o * σ (M_trunc_slice a) = M_trunc_target := by
      dsimp only [M_trunc_slice, M_trunc_target]
      simp_rw [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [termRW]
      let cQ : ℂ := ch q.1 * b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
        (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o
      have hterm_eq : ∀ a : K,
          J_mat bK a o o * σ ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C cQ)) •
            twRow (deg o) (e_dd q.1 * (D_L a (τ_slice_RW q.2.2) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_slice_RW).prod))) =
          (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C cQ)) •
            twRow (deg o) (e_dd q.1 * ((D_L bK (V a) * σ (D_L a (τ_slice_RW q.2.2))) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod)) := by
        intro a
        have hJ_tw : J_mat bK a o o = twRow (deg o) (D_L bK (V a)) := by
          dsimp only [J_mat]; rw [Matrix.diagonal_apply_eq, htw_DV]
        have hmul_smul : ∀ (c : A∞) (x y : RW), x * (c • y) = c • (x * y) := by
          intro c x y
          refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m' => ?_)
          let sD' := (finite_add_eq_of_energy hpos hfin_eW d').toFinset
          rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
            NovikovSeries.coeff_mul_eq_sum (s := sD')
              (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
              (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
            NovikovSeries.coeff_mul_eq_sum (s := sD')
              (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
              (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
            superCoeff_sum, superCoeff_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hsq' : OddSquarefree p m'
          · rw [SuperMvPowerSeries.coeff_mul _ _ hsq', SuperMvPowerSeries.coeff_mul _ _ hsq', Finset.smul_sum]
            simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
            refine Finset.sum_congr rfl fun mm _ => ?_
            rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
            rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
            · rw [hu, one_smul, one_smul]; ring
            · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul]; ring
          · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq',
              SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq', smul_zero]
        rw [hσ_smul, hmul_smul, hJ_tw, hσ_twRow, ← RingHom.map_mul (twRow (deg o)),
          RingHom.map_mul σ, RingHom.map_mul σ, hσ_edd,
          map_list_prod, List.map_map,
          show (σ ∘ τ_slice_RW) = τ_target_RW from funext hσ_τ]
        congr 2
        calc D_L bK (V a) * (e_dd q.1 * (σ (D_L a (τ_slice_RW q.2.2)) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod))
            = (D_L bK (V a) * e_dd q.1) * (σ (D_L a (τ_slice_RW q.2.2)) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod) := by rw [mul_assoc]
          _ = (e_dd q.1 * D_L bK (V a)) * (σ (D_L a (τ_slice_RW q.2.2)) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod) := by rw [he_dd_comm]
          _ = e_dd q.1 * ((D_L bK (V a) * σ (D_L a (τ_slice_RW q.2.2))) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod) := by simp only [mul_assoc]
      refine (Finset.sum_congr rfl fun a _ => hterm_eq a).trans ?_
      rw [← Finset.smul_sum, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul,
        ← hσ_chain bK (τ_slice_RW q.2.2), hσ_τ q.2.2]
    -- Step B: `coefW M_trunc_target d m k 0 = coefW (M_target bK o α) d m k 0`!
    have htarget_eq : coefW M_trunc_target d m k 0 = coefW (M_target bK o α) d m k 0 := by
      dsimp only [coefW]; rw [hM_target, ite_eq_left ⟨rfl, hsq⟩]
      refine htermRW_sum_eq τ_target τ_target_RW hτ_target_supp hτ_target_RW bK o α d m k hsq
        (hfin_target bK (d.val, k) m) S_fin ?_
      intro dd φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne _
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(dd, φ, Λ₁),
        (Set.Finite.mem_toFinset _).mpr ⟨hsum, h1ne, h2ne⟩, Finset.mem_biUnion.mpr ⟨P₁, ?_,
          Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩⟩)
      rw [Finset.mem_finsupp_iff]
      refine ⟨Finset.subset_univ _, fun i _ => Finset.mem_range.mpr ?_⟩
      have hcnt : P₁ i ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
        rw [Multiset.length_sort, ← Finsupp.count_toMultiset]
        exact Multiset.count_le_card i P₁.toMultiset
      dsimp only; omega
    -- Step C: `coefW (∑ a, J_mat bK a o o * σ (M_slice a o α)) d m k 0 = coefW (∑ a, J_mat bK a o o * σ (M_trunc_slice a)) d m k 0`!
    have hslice_eq : coefW (∑ a : K, J_mat bK a o o * σ (M_slice a o α)) d m k 0 =
        coefW (∑ a : K, J_mat bK a o o * σ (M_trunc_slice a)) d m k 0 := by
      have hsum_c : ∀ f : K → RW, coefW (∑ a : K, f a) d m k 0 = ∑ a : K, coefW (f a) d m k 0 := by
        intro f; dsimp only [coefW]
        rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [hsum_c, hsum_c]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [coefW]
      refine congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) ?_
      -- Show `(((J_mat bK a o o * σ (M_slice a o α)).coeff d).coeff m).coeff k = (((J_mat bK a o o * σ (M_trunc_slice a)).coeff d).coeff m).coeff k`!
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum, superCoeff_sum,
        HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [SuperMvPowerSeries.coeff_mul _ _ hsq, SuperMvPowerSeries.coeff_mul _ _ hsq,
        HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
      refine Finset.sum_congr rfl fun mm hmm => ?_
      have hmul_eq : ((((J_mat bK a o o).coeff dd.1).coeff mm.1) * (((σ (M_slice a o α)).coeff dd.2).coeff mm.2)).coeff k =
          ((((J_mat bK a o o).coeff dd.1).coeff mm.1) * (((σ (M_trunc_slice a)).coeff dd.2).coeff mm.2)).coeff k := by
        refine hHahn_mul_congr _ _ _ (loJ a dd.1 mm.1) k ?_ ?_
        · exact (hHahn_low (((J_mat bK a o o).coeff dd.1).coeff mm.1)).choose_spec
        · intro k₂ hk₂
          have hrow1 := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu (M_slice a o α)
            (σ (M_slice a o α))).mp (hσ _) dd.2 mm.2
          have hrow2 := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu (M_trunc_slice a)
            (σ (M_trunc_slice a))).mp (hσ _) dd.2 mm.2
          rw [hrow1, hrow2, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          refine hHahn_mul_congr (wA dd.2 mm.2 t) _ _ (loW dd.2 mm.2 t) k₂ ?_ ?_
          · exact (hHahn_low (wA dd.2 mm.2 t)).choose_spec
          · intro k₃ hk₃
            apply LaurentPolynomial.ext; intro z'
            change coefW (M_slice a o α) t.1 t.2 k₃ z' = coefW (M_trunc_slice a) t.1 t.2 k₃ z'
            by_cases hz' : z' = 0
            · subst hz'
              by_cases hsq_t : OddSquarefree p t.2
              · by_cases hlow_k3 : k₃ < loS a t
                · -- Both sides vanish for `k₃ < loS a t` by `hlow_slice`!
                  have hno : ∀ (dd' : C) (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
                      (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
                      (ex dd', 0) + φ + Λ₁.sum = ((t.1.val, k₃), t.2) →
                      (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
                      τ_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
                      (∀ y ∈ Λ₁, τ_slice y.1 y.2 ≠ 0) →
                      b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                        (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd' P₁) o ≠ 0 → False :=
                    (hlow_slice a o α t.1 t.2).choose_spec k₃ hlow_k3
                  have hL0 : coefW (M_slice a o α) t.1 t.2 k₃ 0 = 0 := by
                    dsimp only [coefW]; rw [hM_slice, ite_eq_left ⟨rfl, hsq_t⟩]
                    rw [finsum_eq_zero_of_forall_eq_zero fun s => ?_, mul_zero]
                    by_cases hc : (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((t.1.val, k₃), t.2) ∧
                        (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length
                    · rw [ite_eq_left hc]
                      by_cases h1 : τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) = 0
                      · rw [h1, map_zero, Finsupp.zero_apply, mul_zero, mul_zero, zero_mul]
                      · by_cases h2 : ∀ y ∈ s.2.2.1, τ_slice y.1 y.2 ≠ 0
                        · by_cases h3 : b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                              (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o = 0
                          · rw [h3, mul_zero]
                          · exact absurd (hno s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hc.1 hc.2 h1 h2 h3) id
                        · push Not at h2
                          obtain ⟨y, hy, hy0⟩ := h2
                          obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
                          have hlen_lt : i.val < (s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
                            rw [List.length_zip, hc.2, min_self]; exact i.isLt
                          have hmem_z : (s.2.2.1.get i, (s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
                              s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·)) := by
                            rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
                          have hz0 : b.repr (τ_slice (s.2.2.1.get i).1 (s.2.2.1.get i).2)
                              ((s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
                            rw [hy0, map_zero, Finsupp.zero_apply]
                          rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
                    · rw [ite_eq_right hc]
                  have hR0 : coefW (M_trunc_slice a) t.1 t.2 k₃ 0 = 0 := by
                    rw [htermRW_sum_eq τ_slice τ_slice_RW hτ_slice_supp hτ_slice_RW a o α t.1 t.2 k₃ hsq_t
                      (hfin_slice a (t.1.val, k₃) t.2) S_fin
                      (fun dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne hbne =>
                        absurd (hno dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne hbne) id)]
                    dsimp only [coefW] at hL0
                    rw [hM_slice, ite_eq_left ⟨rfl, hsq_t⟩] at hL0
                    exact hL0
                  rw [hL0, hR0]
                · -- `k₃ ∈ Icc (loS a t) (k - loJ - loW)` -> covered by `S_fin`!
                  dsimp only [coefW]; rw [hM_slice, ite_eq_left ⟨rfl, hsq_t⟩]
                  symm
                  refine htermRW_sum_eq τ_slice τ_slice_RW hτ_slice_supp hτ_slice_RW a o α t.1 t.2 k₃ hsq_t
                    (hfin_slice a (t.1.val, k₃) t.2) S_fin ?_
                  intro dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne _
                  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
                    Finset.mem_biUnion.mpr ⟨dd, hdd, Finset.mem_biUnion.mpr ⟨mm, hmm,
                    Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨k₃,
                    Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                    Finset.mem_biUnion.mpr ⟨(dd', φ, Λ₁),
                      (Set.Finite.mem_toFinset _).mpr ⟨hsum, h1ne, h2ne⟩,
                      Finset.mem_biUnion.mpr ⟨P₁, ?_,
                        Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩⟩⟩⟩⟩⟩⟩)
                  rw [Finset.mem_finsupp_iff]
                  refine ⟨Finset.subset_univ _, fun i _ => Finset.mem_range.mpr ?_⟩
                  have hcnt : P₁ i ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
                    rw [Multiset.length_sort, ← Finsupp.count_toMultiset]
                    exact Multiset.count_le_card i P₁.toMultiset
                  dsimp only; omega
              · dsimp only [coefW]
                rw [((M_slice a o α).coeff t.1).coeff_eq_zero_of_not_oddSquarefree hsq_t,
                  ((M_trunc_slice a).coeff t.1).coeff_eq_zero_of_not_oddSquarefree hsq_t]
            · dsimp only [coefW]; rw [hM_slice, ite_eq_right (fun h => hz' h.1)]
              symm
              dsimp only [M_trunc_slice, coefW]
              rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum,
                AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
              exact Finset.sum_eq_zero fun q _ =>
                htermRW_z0 τ_slice τ_slice_RW hτ_slice_RW a o α q t.1 t.2 k₃ z' hz'
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
      · rw [hu, one_smul, one_smul]; exact hmul_eq
      · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
          HahnSeries.coeff_neg, HahnSeries.coeff_neg, hmul_eq]
    rw [hslice_eq, halg, htarget_eq]
  · dsimp only [coefW]; rw [hM_target, ite_eq_right hzm]
    by_cases hsq : OddSquarefree p m
    · have hz : z ≠ 0 := fun hz0 => hzm ⟨hz0, hsq⟩
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun a _ => hmul_z0 _ _ (hJ_z0 a o)
        (hσ_z0 _ (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hM_slice, ite_eq_right (fun h => hz' h.1)])) d m k z hz
    · rw [((∑ a : K, J_mat bK a o o * σ (M_slice a o α)).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end HodgeAtoms


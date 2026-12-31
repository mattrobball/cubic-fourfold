module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.evaluated_product_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.tensor_coefficient_basis

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.curve_support

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.parity_membership

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_scalar
public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical BigOperators

namespace HodgeAtoms
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

set_option quotPrecheck false

local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- Evaluation on the completed tensor product makes the divisor letter additive with a pure Laurent unit letter. -/
theorem finiteSlice_pole_add
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    (A : AlgCat.{0} ℂ) [top : TopologicalSpace A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (he : A = coneBulkCompletedAlgebra data)
      (z a₀ : A) (Q : M → A) (β : {n : ℕ // 0 < n} → A)
      (_coord : LaurentConeBulkCoordinatesOn du laur M degM wt db data A top z a₀ Q β)
      (_hz : (eqToIso he).toAlgEquiv z =
        (laurentConeBulkGenerators du laur M degM wt db data).1)
      (ops : LaurentConeBulkOperators A M db z a₀ Q β)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure data (eqToIso he).toAlgEquiv grading 𝒜 F)
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (_ : Function.Injective val) (_ : ∀ x y : M, val (x + y) = val x + val y)
      (enum : J ≃ {a : ℕ // 0 < a})
      (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
      (_ : φ 0 = DirectSum.of _ 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
      (𝒱 : ZMod 2 → Submodule ℂ Hℂ[Y]) [DirectSum.Decomposition 𝒱]
      (BA : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ A)
      (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (c_Y : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (a : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ)
      (u : Fin (L + 1) → A)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → A)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → A)
      (exp_v : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (c_eval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
      (star : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]))
      (_ :
        haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
        filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F
          (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
          (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1
          BA pair c_Y a u h v u' exp_v c_eval star)
      (_ : ∀ i j k d P_red,
        a i j k d P_red =
          if ∀ t, Odd (deg t.1) → P_red t ≤ 1 then
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
              (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0)
          else 0)
      (_ : ∀ i j k d (P₁ : Fin (L + 1) →₀ ℕ), P₁ 0 = 0 →
        (∀ t, Odd (deg t) → P₁ t ≤ 1) →
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d) P₁ =
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
            (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P₁ t else 0) *
          evenProfileCoeff (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2)
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) = 2 then pair ⟨t, ht⟩ d else 0) P₁)
      (_ : ∀ i j k d, {P_red | a i j k d P_red ≠ 0}.Finite)
      (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ),
      let c := productCoeffLinear laur data (eqToIso he).toAlgEquiv val enum
      let coeff (n : ℕ) (w : A) (l : Λ × ℤ) (m : J →₀ ℕ) := c n l m w
      let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let eCoh : Hℂ[Y] ≃ₗ[ℂ] HY := DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
      let bas : Module.Basis (Fin (L + 1)) ℂ HY := (quantumPoincareBasis Y φ).1.map eCoh
      (∀ d n l m, coeff n (c_Y (Multiplicative.ofAdd d)) l m =
        if n = 0 ∧ l = exponent d ∧ m = 0 then 1 else 0) →
      (∀ i n, n ≠ 0 → ∀ l m, coeff n (u i) l m = 0) →
      ∀ (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
        (_ : ∀ d, character d = Complex.exp (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
          pair l (Multiplicative.ofAdd d) * coeff 0 (u l.1) 0 0))
        (B : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HY → Module.Dual ℂ HY)
        (_ : OrdinaryFundamentalSolutionInputs Y B cor)
        (τ : Λ × ℤ → (J →₀ ℕ) → HY)
        (_ : ∀ i, i ≠ 0 → ∀ l m, bas.repr (τ l m) i =
          coeff 0 (u i) l m - if deg i = 2 ∧ l = 0 ∧ m = 0 then coeff 0 (u i) 0 0 else 0)
        {Ξ : Type} (κ : Ξ → Hℂ[Y]) (χ : Ξ → M →+ ℂ) (w : Ξ → ℂ)
        (j : J) (ξ : Ξ) (η : Λ →+ ℂ) (_ : ∀ q, η (val q) = χ ξ q)
        (ρ : Λ × ℤ →+ ℂ) (_ : ∀ l, ρ l = η l.1 + (l.2 : ℂ) * w ξ)
        (c₀ : HY) (y : Hℂ[Y] ⊗[ℂ] A)
        (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial HY),
        let bas₀ := (quantumPoincareBasis Y φ).1
        let point := ∑ i, bas₀ i ⊗ₜ[ℂ] u i
        (∀ b : M,
          let bounded := fun d => ∃ a : M, val a = (exponent d).1 ∧ wt a ≤ wt b
          {d | bounded d}.Finite ∨
            ((∀ i k, i ≠ 0 → bas.repr (τ (val 0,k) 0) i = 0) ∧
             ∀ W : ℤ, {d | bounded d ∧ novikov_ring.actualNovikovGrading Y.over
               (TopologicalSpace.dim Y.over.left) d ≤ W}.Finite)) →
        (∀ l m, tensorCoefficient eCoh.toLinearMap (c 0 l m) point =
          τ l m + if (l,m) = 0 then c₀ else 0) →
        (∀ l m n, (v_poly l m).coeff n = tensorCoefficient eCoh.toLinearMap (c n l m) y) →
        (∀ (q : ZMod 2) (r : A), r ∈ 𝒜 q → ops.parity r = (-1 : ℤ) ^ q.val • r) →
        (∀ i, bas₀.repr (κ ξ) i ≠ 0 → deg i = 2) →
        ∀ (hdeg : deg 0 = 0) (k : ℤ) (a : ℂ) (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ),
          (¬ ∃ i, Odd (2 - (db (enum i) : ℤ)) ∧ 1 < m i) →
          let D := divisorLetterFamily ρ (eCoh (κ ξ)) τ
          let W := fun (l' : Λ × ℤ) (m' : J →₀ ℕ) =>
            if l' = (0,k) ∧ m' = 0 then a • bas 0 else 0
          let S := fun P => (bulkStarFamily Y (fun i => 2 - (db (enum i) : ℤ))
            exponent character bas deg B cor τ 0 P v_poly l m).coeff n
          S (fun p q => D p q + W p q) = S D + S W := by
  letI := laur.commRing
  letI := laur.algebra
  intro he z a₀ Q β coord hz ops grading _ _ 𝒜 _ F hstruct Λ J _ _ val hval hvadd enum
    Y L φ deg hφ hunit 𝒱 _ BA pair c_Y a u h v u' exp_v c_eval star hfil ha_def hdiv_eq
    hred_fin exponent
  intro c coeff HY eCoh bas hexp hu_zfree character hchar B cor hIn τ hτ
    Ξ κ χ w j ξ η hη ρ hρ c₀ y v_poly bas₀ point hfinite hpoint hv hpar hκ
  let bA := Algebra.TensorProduct.basis A (quantumPoincareBasis Y φ).1
  let fam (f : A ⊗[ℂ] Hℂ[Y]) (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) : HY :=
    ∑ i, coeff n (bA.repr f i) l m • bas i
  let leftC := κ ξ ⊗ₜ[ℂ] (1 : A) +
    LinearMap.lTensor Hℂ[Y] (ops.curveDerivation (χ ξ) (w ξ)) point
  let flip := TensorProduct.comm ℂ Hℂ[Y] A
  letI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  have hu (i : Fin (L+1)) : u i ∈ 𝒜 (deg i : ZMod 2) := by
    have hp := grading_mem_parity hfil _ _ _ (u_mem_grading hfil i)
    simpa only [Int.cast_natCast] using hp
  have hval0 : val 0 = 0 := by
    have h0 := hvadd 0 0
    rw [zero_add] at h0
    exact (add_left_cancel (show val 0 + val 0 = val 0 + 0 by rw [← h0,add_zero]))
  have hout : ∀ n l k m r, l ∉ Set.range val → c n (l,k) m r = 0 := by
    intro n l k m r hl
    simp only [c, productCoeffLinear_apply, productCoeffFun_eq, dite_eq_right hl]
  have hrange : ∀ d, (exponent d).1 ∈ Set.range val := by
    intro d
    by_contra hn
    have hu := hexp d 0 (exponent d) 0
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩] at hu
    exact zero_ne_one ((hout 0 (exponent d).1 (exponent d).2 0 (c_Y (Multiplicative.ofAdd d)) hn).symm.trans hu)
  have hU : ∀ i l k m, l ∉ Set.range val → bas.repr (τ (l,k) m) i = 0 := by
    intro i l k m hl
    have hn : ((l,k),m) ≠ (0 : (Λ × ℤ) × (J →₀ ℕ)) := by
      intro heq
      exact hl ⟨0,hval0.trans (congrArg (fun p : (Λ × ℤ) × (J →₀ ℕ) => p.1.1) heq.symm)⟩
    have ht := hpoint (l,k) m
    rw [ite_eq_right hn, add_zero] at ht
    have hτ0 : τ (l,k) m = 0 := by
      rw [← ht]
      have h0 : ∀ r, c 0 (l,k) m r = 0 := fun r => hout 0 l k m r hl
      simp only [point, map_sum, tensorCoefficient_tmul, h0, zero_smul,
        Finset.sum_const_zero]
    rw [hτ0, map_zero, Finsupp.zero_apply]
  have hv' : ∀ l m n, (v_poly l m).coeff n = fam (flip y) n l m := by
    intro l m n
    rw [hv]
    conv_lhs => rw [← flip.symm_apply_apply y]
    rw [tensorCoefficient_comm_basis (quantumPoincareBasis Y φ).1 eCoh.toLinearMap
      (c n l m) (flip y)]
    rfl
  let good (t : ℤ) (x : A ⊗[ℂ] Hℂ[Y]) : Prop :=
    (∀ i, bA.repr x i ∈ 𝒜 ((t : ZMod 2) + (deg i : ZMod 2))) ∧
    (∀ n l m, n ≠ 0 → fam x n l m = 0)
  have hs : ∀ t x, good t (flip x) → ∀ n l m,
      (¬ ∃ i, Odd (2 - (db (enum i) : ℤ)) ∧ 1 < m i) →
      tensorCoefficient eCoh.toLinearMap (c n l m) (flip.symm (star (flip x) (flip y))) =
        (bulkStarFamily Y (fun i => 2 - (db (enum i) : ℤ)) exponent character bas deg B cor τ t
          (fun l' m' => tensorCoefficient eCoh.toLinearMap (c 0 l' m') x)
          v_poly l m).coeff n := by
    intro t x hx n l m hm
    have hle : ∀ i, Odd (db (enum i)) → m i ≤ 1 := by
      intro i hi
      apply le_of_not_gt
      intro hlt
      refine hm ⟨i,?_,hlt⟩
      rw [Int.odd_sub']
      simp [Int.odd_natCast, hi]
    let ok := fun (i j k : Fin (L+1)) d (p : Fin (L+1) →₀ ℕ) =>
      a i j k (Multiplicative.ofAdd d) (fun r => p r.1) ≠ 0
    have support := fun (i j k : Fin (L+1)) =>
      evaluatedProduct_curve_support wt hwt_pos hwt_fin val hval hvadd 0 exponent hrange
        (ok i j k) (fun r => c 0 r.1 r.2 (bA.repr (flip x) i))
        (fun _ _ _ h => hout _ _ _ _ _ h)
        (fun n r => c n r.1 r.2 (bA.repr (flip y) j))
        (fun _ _ _ _ h => hout _ _ _ _ _ h)
        (fun i r => bas.repr (τ r.1 r.2) i) hU
        (by
          intro b
          rcases hfinite b with hb | ⟨hu,hb⟩
          · exact Or.inl hb
          refine Or.inr ⟨hu,?_⟩
          intro p
          let I : Fin (L+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm
            (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then p t else 0)
          let W := (deg i : ℤ) + deg j + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ) -
            Finsupp.weight (fun t => 2 - (deg t : ℤ)) I
          refine (hb W).subset ?_
          rintro d ⟨hbd,hd⟩
          refine ⟨hbd,?_⟩
          have hne : bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k d I ≠ 0 := by
            dsimp only [ok] at hd
            rw [ha_def] at hd
            split at hd
            · exact hd
            · exact (hd rfl).elim
          exact (le_sub_iff_add_le.mpr
            (bulkCorrelatorCoefficient_degree Y (⇑φ) deg hφ i j k d I hne).le)) l m
    choose S hS using support
    let allS := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
      Finset.univ.biUnion fun k => S i j k
    have hprod := evaluatedProduct_coefficients_tensorCoefficient hdu laur data hwt_pos
      hwt_fin (eqToIso he).toAlgEquiv grading 𝒜 F hstruct val hval hvadd enum Y φ deg hφ
      hunit 𝒱 BA pair c_Y a u h v u' exp_v c_eval star hfil ha_def hdiv_eq hred_fin exponent
    have heq : ∀ n l m r, c n l m r =
        productCoeffFun laur data (eqToIso he).toAlgEquiv val enum n l m r :=
      fun n l m r => productCoeffLinear_apply laur data _ val enum n l m r
    have hform := fun n l m r => (heq n l m r).trans
      (productCoeffFun_eq laur data (eqToIso he).toAlgEquiv val enum n l m r)
    dsimp only at hprod
    simp only [← hform] at hprod
    have hh := hprod hexp (fun i _ => hu_zfree i) character hchar B cor hIn τ hτ t (flip x) (flip y)
      hx.1 hx.2 v_poly hv' l m n hle (by
        refine ⟨allS,?_⟩
        intro d i j k n ψ φ p L hp _ hlen he ha hy hx hu
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
          ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,
            hS i j k d n ψ φ p L hp hlen he ha hy hx hu⟩⟩⟩) c (fun _ _ _ _ => rfl)
    simp only [flip, LinearEquiv.symm_apply_apply] at hh
    exact hh
  have hD (D : A →ₗ[ℂ] A) (i : Fin (L+1)) :
      bA.repr (flip (LinearMap.lTensor Hℂ[Y] D point)) i = D (u i) := by
    simp only [point, flip, bA, bas₀, map_sum, LinearMap.lTensor_tmul,
      TensorProduct.comm_tmul, Finsupp.finsetSum_apply, Algebra.TensorProduct.basis_repr_tmul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Module.Basis.repr_self, Finsupp.single_apply, hki]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  have hCcoord (i : Fin (L+1)) :
      bA.repr (flip leftC) i =
        algebraMap ℂ A (bas₀.repr (κ ξ) i) + ops.curveDerivation (χ ξ) (w ξ) (u i) := by
    dsimp only [leftC]
    rw [map_add, map_add, Finsupp.add_apply, hD]
    simp [flip, bA, bas₀, TensorProduct.comm_tmul, Algebra.TensorProduct.basis_repr_tmul]
  have hC : good 0 (flip leftC) := by
    constructor
    · intro i
      rw [hCcoord, Int.cast_zero, zero_add]
      refine (𝒜 _).add_mem ?_ (ops.curveDerivation_mem 𝒜 hpar _ _ _ _ (hu i))
      by_cases hki : bas₀.repr (κ ξ) i = 0
      · rw [hki,map_zero]
        exact (𝒜 _).zero_mem
      rw [hκ i hki, ZMod.natCast_self, Algebra.algebraMap_eq_smul_one]
      exact (𝒜 _).smul_mem _ (SetLike.one_mem_graded 𝒜)
    · intro n l m hn
      refine Finset.sum_eq_zero fun i _ => ?_
      have hone : c n l m 1 = 0 := by
        simp only [c, productCoeffLinear_apply]
        rw [productCoeffFun_one laur data _ val enum n l m hval hval0,
          ite_eq_right (fun h => hn h.1)]
      have hcurve : c n l m (ops.curveDerivation (χ ξ) (w ξ) (u i)) = 0 := by
        have h0 := hu_zfree i n hn l m
        simp only [coeff, c, productCoeffLinear_apply] at h0 ⊢
        rw [productCoeffFun_curveDerivation du hdu laur degM wt db data val enum A top z a₀
          Q β coord ops he (χ ξ) η hη (w ξ) n l m (u i),h0,mul_zero]
      dsimp only [coeff]
      rw [hCcoord, map_add, Algebra.algebraMap_eq_smul_one, map_smul, hone, smul_zero,
        hcurve, zero_add, zero_smul]
  intro hdeg k a n l m hm D W S
  obtain ⟨x,hx,hxc⟩ := finiteSlice_pole_scalar hdu laur data (eqToIso he).toAlgEquiv
    grading 𝒜 F hstruct val enum hval hval0 k a
  let T := bas₀ 0 ⊗ₜ[ℂ] x
  have hTcoord (i : Fin (L+1)) : bA.repr (flip T) i = if i = 0 then x else 0 := by
    simp [T, flip, bA, bas₀, Algebra.TensorProduct.basis_repr_tmul,
      Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hT : good 0 (flip T) := by
    constructor
    · intro i
      rw [hTcoord]
      by_cases hi : i = 0
      · subst i
        simpa only [ite_true, hdeg, Nat.cast_zero, Int.cast_zero, zero_add] using
          grading_mem_parity hfil _ _ _ hx
      · rw [ite_eq_right hi]
        exact Submodule.zero_mem _
    · intro n l m hn
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [coeff]
      rw [hTcoord]
      split
      · rw [hxc, ite_eq_right (fun h => hn h.1), zero_smul]
      · rw [map_zero, zero_smul]
  have hsum : good 0 (flip (leftC + T)) := by
    rw [map_add]
    constructor
    · intro i
      rw [map_add,Finsupp.add_apply]
      exact (𝒜 _).add_mem (hC.1 i) (hT.1 i)
    · intro n l m hn
      have he : fam (flip leftC + flip T) n l m = fam (flip leftC) n l m + fam (flip T) n l m := by
        simp only [fam, coeff, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      rw [he,hC.2 _ _ _ hn,hT.2 _ _ _ hn,add_zero]
  let read := fun (x : Hℂ[Y] ⊗[ℂ] A) l m => tensorCoefficient eCoh.toLinearMap (c 0 l m) x
  have hreadT : read T = W := by
    funext p q
    dsimp only [read,T,W]
    rw [tensorCoefficient_tmul, hxc]
    simp only [true_and]
    split
    · rfl
    · rw [zero_smul]
  have hreadC : read leftC = D := by
    funext p q
    have hone : c 0 p q 1 = if (p,q) = 0 then 1 else 0 := by
      simp only [c, productCoeffLinear_apply]
      rw [productCoeffFun_one laur data _ val enum 0 p q hval hval0]
      simp [Prod.ext_iff]
    have hcurve (t : A) : c 0 p q (ops.curveDerivation (χ ξ) (w ξ) t) = ρ p * c 0 p q t := by
      simp only [c, productCoeffLinear_apply,hρ]
      exact productCoeffFun_curveDerivation du hdu laur degM wt db data val enum A top z a₀ Q β
        coord ops he (χ ξ) η hη (w ξ) 0 p q t
    dsimp only [read,leftC,D]
    rw [map_add, tensorCoefficient_tmul, hone, tensorCoefficient_lTensor eCoh.toLinearMap _ _ _ _
      hcurve, hpoint, divisorLetterFamily_def]
    by_cases h : (p,q) = 0
    · have hp : p = 0 := (Prod.mk.inj h).1
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, hp, map_zero, one_smul, zero_smul, zero_smul, zero_add, add_zero]; rfl
    · simp only [ite_eq_right h,zero_smul,zero_add,add_zero]
  have hread : read (leftC + T) = fun p q => D p q + W p q := by
    rw [← hreadC,← hreadT]
    funext p q
    exact map_add _ _ _
  rw [← hread, ← hreadC, ← hreadT]
  dsimp only [S,read]
  rw [← hs _ _ hsum n l m hm, ← hs _ _ hC n l m hm, ← hs _ _ hT n l m hm,
    map_add flip leftC T, map_add star, AddMonoidHom.add_apply, map_add, map_add]
end HodgeAtoms

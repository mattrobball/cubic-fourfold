module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.fundamental_solution_novikov_qde
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.reindex
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.star_constant.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.star_zero.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.tangent_transport
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.section_transport
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.weight_bound.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

namespace HodgeAtoms

/-- On the master blowup, the differential equation in the direction of a degree-two class `ξ`
holds for every constant basis section: the product of `ξ` with the basis section `i` is a
polynomial family without the loop variable, of weight `degree i + 2`. -/
theorem masterConstantSections_divisor_qde
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) (N : ℕ) :
    let W := masterEquivariantTarget X I
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let A := Polynomial ℂ
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let D := effectiveNumericalCurveClasses W.structureMap
    letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
    let J := Fin N ×ₗ ℕ
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H),
        GeometricBorelFundamentalSolutionInputs W B cor →
        let bulk (a : J) : H := ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1
        let odd (a : J) : Bool := decide (degree (ofLex a).1 % 2 = 1)
        let basisOdd (a : Fin N) : Bool := decide (degree a % 2 = 1)
        ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2,
          let ξH : H := DirectSum.of
            (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
          ∃ q : Fin N → D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A),
            (∀ i d m u, q i d m u ≠ 0 → u.2 = 0) ∧
            (∀ i, FourierPositiveInputWeight (novikovCurveDegree W)
              (fun a : J => 2 - (degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)) degree
              (degree i + 2) (q i)) ∧
            ∀ (i : Fin N) (d : D) (m : J →₀ ℕ) (j : ℕ), (∀ k, odd k = true → m k ≤ 1) →
              Polynomial.C (equivariantDegreeTwoCharacter W ξ d) •
                  genusZeroFundamentalSolution B bulk odd cor (b i) (basisOdd i) d m (j + 1) +
                ξH * genusZeroFundamentalSolution B bulk odd cor (b i) (basisOdd i) d m j =
              fundamentalSolutionTangentCoefficient B bulk odd cor b basisOdd (q i) d m
                (-(j : ℤ)) := by
  dsimp only
  intro b one degree hbone hdeg B cor hgeo ξ
  let W := masterEquivariantTarget X I
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let A := Polynomial ℂ
  let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let D := effectiveNumericalCurveClasses W.structureMap
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
  let J := Fin N ×ₗ ℕ
  let bulk (a : J) : H := ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1
  let odd (a : J) : Bool := decide (degree (ofLex a).1 % 2 = 1)
  let basisOdd (a : Fin N) : Bool := decide (degree a % 2 = 1)
  let ξH : H := DirectSum.of
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
  let Idx := {a : ℕ // 0 < a}
  let L0 : ℕ := N - 1
  obtain ⟨equ, hequ0⟩ := finUnitReindex one
  let degree' : Fin (L0 + 1) → ℕ := fun j => degree (equ j)
  let φ : Module.Basis (Fin (L0 + 1)) A H := b.reindex equ.symm
  have hφapply : ∀ j : Fin (L0 + 1), φ j = b (equ j) := by
    intro j
    rw [show φ j = (b.reindex equ.symm) j from rfl, Module.Basis.reindex_apply,
      Equiv.symm_symm]
  have hunit : φ 0 = 1 := by
    rw [hφapply 0, hequ0, hbone]
  have hhomogφ : ∀ j k, k ≠ degree' j → (φ j) k = 0 := by
    intro j k hk
    rw [hφapply j]
    exact hdeg (equ j) k hk
  let canonicalIdx : Fin (L0 + 1) × ℕ → Idx := fun q =>
    ⟨q.2 * (L0 + 1) + q.1.val + 1, Nat.succ_pos _⟩
  have hcanon : ∀ q : Fin (L0 + 1) × ℕ,
      equivariantBulkIndex L0 (canonicalIdx q) = q := fun q =>
    equivariantBulkIndex_canonical L0 q
  have hcanon_left : ∀ a : Idx,
      canonicalIdx (equivariantBulkIndex L0 a) = a := fun a =>
    equivariantBulkIndex_canonical_left L0 a
  let idxEquiv : J ≃ Idx :=
    { toFun := fun j => canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2)
      invFun := fun a => ofLex (equ (equivariantBulkIndex L0 a).1, (equivariantBulkIndex L0 a).2)
      left_inv := by
        intro j
        simp only [hcanon]
        have h1 : equ (equ.symm (ofLex j).1) = (ofLex j).1 := Equiv.apply_symm_apply _ _
        rw [h1]
        cases j with
        | mk j' => rfl
      right_inv := by
        intro a
        have h1 : equ.symm (equ (equivariantBulkIndex L0 a).1) = (equivariantBulkIndex L0 a).1 := by
          rw [Equiv.symm_apply_apply]
        change canonicalIdx (equ.symm (equ (equivariantBulkIndex L0 a).1),
          (equivariantBulkIndex L0 a).2) = a
        rw [h1, hcanon_left a] }
  have hidx_apply : ∀ j : J, idxEquiv j =
      canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2) := fun j => rfl
  let bulkSrc : Idx → H := fun a => equivariantBulkClass W φ a
  let thetaI : Idx → ℤ := fun a => 2 - (equivariantBulkDegree degree' a : ℤ)
  let thetaJ : J → ℤ := fun a =>
    2 - (degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
  have htheta : ∀ j : J, thetaI (idxEquiv j) = thetaJ j := by
    intro j
    rw [hidx_apply j]
    dsimp only [thetaI, thetaJ, canonicalIdx, equivariantBulkDegree, degree']
    rw [equivariantBulkIndex_canonical L0 (equ.symm (ofLex j).1, (ofLex j).2)]
    dsimp only
    rw [Equiv.apply_symm_apply]
    push_cast
    ring
  have hbulk : ∀ j : J, bulkSrc (idxEquiv j) = bulk j := by
    intro j
    rw [hidx_apply j]
    change equivariantBulkClass W φ (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2)) =
      ((Polynomial.X : A) ^ (ofLex j).2) • b (ofLex j).1
    change borelLambda (ComplexPoint W.over) ℂ ^
        (equivariantBulkIndex L0 (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2))).2 *
        φ ((equivariantBulkIndex L0 (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2))).1) =
      ((Polynomial.X : A) ^ (ofLex j).2) • b (ofLex j).1
    rw [equivariantBulkIndex_canonical L0 (equ.symm (ofLex j).1, (ofLex j).2)]
    dsimp only
    rw [hφapply, Equiv.apply_symm_apply]
    change (borelLambda (ComplexPoint W.over) ℂ) ^ (ofLex j).2 * b (ofLex j).1 =
      Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
        ((Polynomial.X : A) ^ (ofLex j).2) * b (ofLex j).1
    rw [map_pow, Polynomial.aeval_X]
  let oddI : Idx → Bool := equivariantBulkOdd degree'
  let oddJ : J → Bool := fun a => decide (Odd (thetaJ a))
  have odd_shift : ∀ (d : ℕ) (k : ℤ), Odd (2 - (d : ℤ) - 2 * k) ↔ Odd d := by
    intro d k
    rw [← Int.odd_natCast d]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨-t - k, by omega⟩
    · rintro ⟨t, ht⟩
      exact ⟨-t - k, by omega⟩
  have hdecide : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) → decide p = decide q := by
    intro p q _ _ hpq
    by_cases hp : p
    · simp [hp, hpq.mp hp]
    · have hq : ¬ q := fun h => hp (hpq.mpr h)
      simp [hp, hq]
  have decide_odd_eq : ∀ (d : ℕ) [Decidable (Odd d)] [Decidable (d % 2 = 1)],
      decide (Odd d) = decide (d % 2 = 1) := by
    intro d _ _
    exact hdecide Nat.odd_iff
  have hoddI : ∀ j : Idx, oddI j = decide (Odd (thetaI j)) := by
    intro j
    dsimp only [oddI, thetaI]
    rw [equivariantBulkOdd_apply]
    have h := hdecide (odd_shift (equivariantBulkDegree degree' j) 0)
    simpa using h.symm
  have hoddJ : ∀ j : J, oddJ j = decide (Odd (thetaJ j)) := fun j => rfl
  have hoddJ_target : oddJ = odd := by
    funext a
    dsimp only [oddJ, odd, thetaJ]
    apply hdecide
    exact (odd_shift (degree (ofLex a).1) ((ofLex a).2 : ℤ)).trans Nat.odd_iff
  have hbasisOdd_value : ∀ i : Fin N,
      decide (Odd (degree i)) = decide (degree i % 2 = 1) := by
    intro i
    exact hdecide Nat.odd_iff
  have hbasisOdd_fun : (fun i : Fin N => decide (Odd (degree i))) =
      (fun i : Fin N => decide (degree i % 2 = 1)) := by
    funext i
    exact hbasisOdd_value i
  have hbasisOdd_target : (fun i : Fin N => decide (Odd (degree i))) = basisOdd := by
    funext i
    dsimp only [basisOdd]
    exact hbasisOdd_value i
  have hdeg_eq : ∀ k : Fin N, degree' (equ.symm k) = degree k := by
    intro k
    simp only [degree', Equiv.apply_symm_apply]
  have hbasis_eq : ∀ k : Fin N, (fun i : Fin (L0 + 1) => φ i) (equ.symm k) = b k := by
    intro k
    simp only [hφapply, Equiv.apply_symm_apply]
  let constFam : Fin (L0 + 1) → EquivariantConnection.Family (ComplexPoint W.over) D Idx :=
    fun a d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ a) else 0
  let absConstFam : Fin (L0 + 1) → EquivariantConnection.Family (ComplexPoint W.over) D Idx :=
    fun a e n =>
      @ite (BorelLoopCohomologyRing (ComplexPoint W.over) ℂ) (e = 0 ∧ n = 0)
        (@instDecidableAnd (e = 0) (n = 0) (Classical.propDecidable (e = 0))
          (@decEq (Idx →₀ ℕ)
            (@Finsupp.instDecidableEq Idx ℕ (inferInstance : Zero ℕ)
              (LinearOrder.toDecidableEq (α := Idx)) (inferInstance : DecidableEq ℕ)) n 0))
        (Polynomial.C (φ a)) 0
  let starFam (a : Fin (L0 + 1)) :
      EquivariantConnection.Family (ComplexPoint W.over) D Idx :=
    EquivariantConnection.star B (equivariantBulkDegree degree')
      (fun t => bulkSrc t (equivariantBulkDegree degree' t)) cor 2 ξ (constFam a)
  let famToFinsupp
      (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
      (d : D) (m : Idx →₀ ℕ) : (Fin (L0 + 1) × ℕ) →₀ A :=
    (f d m).support.sum fun k =>
      ∑ j : Fin (L0 + 1), Finsupp.single (j, k) (φ.repr ((f d m).coeff k) j)
  let qI : Fin (L0 + 1) → D → (Idx →₀ ℕ) → ((Fin (L0 + 1) × ℕ) →₀ A) :=
    fun a d m => famToFinsupp (starFam a) d m
  have hconst_to_abs : ∀ a : Fin (L0 + 1), constFam a = absConstFam a := by
    intro a
    funext d' m'
    dsimp only [constFam, absConstFam]
    by_cases h : d' = 0 ∧ m' = 0 <;> simp [h]
  have hstarFam_abs : ∀ a : Fin (L0 + 1), starFam a =
      EquivariantConnection.star B (equivariantBulkDegree degree')
        (fun t => bulkSrc t (equivariantBulkDegree degree' t)) cor 2 ξ (absConstFam a) := by
    intro a
    dsimp only [starFam]
    exact congrArg (fun f => EquivariantConnection.star B (equivariantBulkDegree degree')
      (fun t => bulkSrc t (equivariantBulkDegree degree' t)) cor 2 ξ f) (hconst_to_abs a)
  have hstarFam_coeff : ∀ (a : Fin (L0 + 1)) (d : D) (m : Idx →₀ ℕ),
      starFam a d m = Polynomial.C (EquivariantConnection.gradedProductCoefficient B
        (fun j => decide (Odd (equivariantBulkDegree degree' j)))
        (fun j => DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
          (equivariantBulkDegree degree' j)
          (bulkSrc j (equivariantBulkDegree degree' j)))
        cor false
        (DirectSum.of (fun t : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type)) 2 ξ)
        (φ a) d m) := by
    intro a d m
    have hstarC := star_constant_family (ComplexPoint W.over) B (equivariantBulkDegree degree')
      (fun t => bulkSrc t (equivariantBulkDegree degree' t)) cor 2 ξ (φ a) d m (by decide)
    have h2 : EquivariantConnection.star B (equivariantBulkDegree degree')
        (fun t => bulkSrc t (equivariantBulkDegree degree' t)) cor 2 ξ (absConstFam a) d m =
        Polynomial.C (EquivariantConnection.gradedProductCoefficient B
          (fun j => decide (Odd (equivariantBulkDegree degree' j)))
          (fun j => DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
            (equivariantBulkDegree degree' j)
            (bulkSrc j (equivariantBulkDegree degree' j)))
          cor false
          (DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type)) 2 ξ)
          (φ a) d m) := by
      dsimp only [absConstFam]
      exact hstarC
    rw [show starFam a d m = EquivariantConnection.star B (equivariantBulkDegree degree')
        (fun t => bulkSrc t (equivariantBulkDegree degree' t)) cor 2 ξ (absConstFam a) d m from
      congrArg (fun F => F d m) (hstarFam_abs a)]
    exact h2
  have hfamToFinsupp_apply : ∀ (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
      (d : D) (m : Idx →₀ ℕ) (b0 : Fin (L0 + 1)) (z : ℕ),
      famToFinsupp f d m (b0, z) = φ.repr ((f d m).coeff z) b0 := by
    intro f d m b0 z
    rw [show famToFinsupp f d m = (f d m).support.sum fun k =>
      ∑ j : Fin (L0 + 1),
        Finsupp.single (j, k) (φ.repr ((f d m).coeff k) j) from rfl]
    rw [Finset.sum_apply']
    trans ∑ k ∈ (f d m).support,
      (if k = z then φ.repr ((f d m).coeff k) b0 else 0)
    · apply Finset.sum_congr rfl
      intro k hk
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
      by_cases hkz : k = z
      · subst hkz
        simp
      · simp [hkz]
    · by_cases hz : z ∈ (f d m).support
      · rw [Finset.sum_eq_single z]
        · simp
        · intro k hk hkz
          simp [hkz]
        · intro hznot
          exact absurd hz hznot
      · have hc0 : (f d m).coeff z = 0 := by
          by_contra hc
          exact hz (Polynomial.mem_support_iff.mpr hc)
        rw [hc0, map_zero]
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro k hk
        by_cases hkz : k = z
        · subst hkz
          rw [hc0, map_zero]
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          simp
        · simp [hkz]
  have hloop : ∀ i d m u, qI i d m u ≠ 0 → u.2 = 0 := by
    intro a d m u hu
    obtain ⟨b0, z⟩ := u
    by_contra hz
    have hcz : (starFam a d m).coeff z = 0 := by
      have h := congrArg (fun p => p.coeff z) (hstarFam_coeff a d m)
      simpa [Polynomial.coeff_C, hz] using h
    have hq := hfamToFinsupp_apply (starFam a) d m b0 z
    rw [hq, hcz] at hu
    simp at hu
  have hweight : ∀ a : Fin (L0 + 1),
      FourierPositiveInputWeight (novikovCurveDegree W) thetaI degree' (degree' a + 2) (qI a) := by
    intro a
    rw [fourierPositiveInputWeight_iff]
    refine ⟨?_, ?_⟩
    · intro d m hbad
      obtain ⟨j, hoj, hgt⟩ := hbad
      have hg0 : EquivariantConnection.gradedProductCoefficient B
          (fun j0 => decide (Odd (equivariantBulkDegree degree' j0)))
          (fun j0 => DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
            (equivariantBulkDegree degree' j0)
            (bulkSrc j0 (equivariantBulkDegree degree' j0)))
          cor false
          (DirectSum.of (fun t : ℕ =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type)) 2 ξ)
          (φ a) d m = 0 := by
        rw [EquivariantConnection.gradedProductCoefficient_eq]
        have hr : ∃ j0 ∈ m.support,
            (fun j0 => decide (Odd (equivariantBulkDegree degree' j0))) j0 = true ∧ 1 < m j0 := by
          refine ⟨j, Finsupp.mem_support_iff.mpr ?_, ?_, hgt⟩
          · intro h0
            omega
          · rw [decide_eq_true_eq]
            have hodd := (odd_shift (equivariantBulkDegree degree' j) 0).mp ?_
            · exact hodd
            · simpa using hoj
        simp [descendantBulkCoefficient_of_repeated _ m _ hr]
      have hz : starFam a d m = 0 := by
        rw [hstarFam_coeff a d m, hg0]
        simp
      ext u
      obtain ⟨b0, z⟩ := u
      rw [hfamToFinsupp_apply]
      rw [hz]
      simp
    · intro d m b0 z k hk
      have hsum : m.sum (fun j e => (e : ℤ) * thetaI j) =
          equivariantBulkMonomialWeight degree' m := by
        have hm : m = ∑ j ∈ m.support, Finsupp.single j (m j) := by
          ext j
          rw [Finsupp.finsetSum_apply]
          by_cases hj : j ∈ m.support
          · rw [Finset.sum_eq_single j]
            · simp [Finsupp.single_apply]
            · intro c hc hcj
              simp [Finsupp.single_apply, hcj]
            · intro hjnot
              exact absurd hj hjnot
          · have hmj : m j = 0 := Finsupp.notMem_support_iff.mp hj
            rw [hmj]
            symm
            apply Finset.sum_eq_zero
            intro c hc
            by_cases hcj : c = j
            · subst hcj
              simp [hmj]
            · simp [Finsupp.single_apply, hcj]
        rw [Finsupp.sum]
        conv_rhs => rw [hm, equivariantBulkMonomialWeight_sum_single_subtype]
      by_cases hz : z = 0
      · subst hz
        have hq := hfamToFinsupp_apply (starFam a) d m b0 0
        have hcoeff0 : (starFam a d m).coeff 0 =
            EquivariantConnection.gradedProductCoefficient B
              (fun j => decide (Odd (equivariantBulkDegree degree' j)))
              (fun j => DirectSum.of (fun t : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
                (equivariantBulkDegree degree' j)
                (bulkSrc j (equivariantBulkDegree degree' j)))
              cor false
              (DirectSum.of (fun t : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type)) 2 ξ)
              (φ a) d m := by
          have h := congrArg (fun p => p.coeff 0) (hstarFam_coeff a d m)
          simpa using h
        rw [hq, hcoeff0] at hk
        have hdeg :=
          star_constFam_repr_degree W ω degree' φ hhomogφ B cor hgeo ξ a b0 d m k hk
        simpa [hsum] using hdeg
      · have hq := hfamToFinsupp_apply (starFam a) d m b0 z
        have hcz : (starFam a d m).coeff z = 0 := by
          have h := congrArg (fun p => p.coeff z) (hstarFam_coeff a d m)
          simpa [Polynomial.coeff_C, hz] using h
        rw [hq, hcz] at hk
        simp at hk
  let Xmul : H →ₗ[A] H :=
    { toFun := fun x => ξH * x
      map_add' := fun x y => mul_add ξH x y
      map_smul' := fun p x => by
        change ξH * (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p * x) =
          Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p * (ξH * x)
        calc ξH * (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p * x)
            = (ξH * Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p) * x := by
              rw [mul_assoc]
          _ = (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p * ξH) * x := by
              exact congrArg (fun y => y * x)
                (Commute.eq (borelLambda_aeval_commute (ComplexPoint W.over) p ξH)).symm
          _ = Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p * (ξH * x) := by
              rw [mul_assoc] }
  have hCsmul : ∀ (c : ℂ) (x : H), (Polynomial.C c : A) • x = c • x := by
    intro c x
    change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
      (Polynomial.C c) * x = c • x
    rw [Polynomial.aeval_C, Algebra.smul_def]
  have hqde :=
    (fundamentalSolutionNovikovQDE.2 X I g ω degree' φ hunit hhomogφ B cor hgeo ξ).2
  have hqde_transport : ∀ (i : Fin (L0 + 1)) (d : D) (m : Idx →₀ ℕ) (j : ℕ),
      (∀ k, oddI k = true → m k ≤ 1) →
      Polynomial.C (equivariantDegreeTwoCharacter W ξ d) •
          genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
            (decide (Odd (degree' i))) d m (j + 1) +
        Xmul (genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
          (decide (Odd (degree' i))) d m j) =
      fundamentalSolutionTangentCoefficient B bulkSrc oddI cor (fun i => φ i)
        (fun i => decide (Odd (degree' i))) (qI i) d m (-(j : ℤ)) := by
    intro i d m j hm
    have h := hqde i d m j
    have h' : equivariantDegreeTwoCharacter W ξ d •
        genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
          (decide (Odd (degree' i))) d m (j + 1) +
        ξH * genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
          (decide (Odd (degree' i))) d m j =
        fundamentalSolutionTangentCoefficient B bulkSrc oddI cor (fun i => φ i)
          (fun i => decide (Odd (degree' i))) (qI i) d m (-(j : ℤ)) := by
      have h2 : equivariantDegreeTwoCharacter W ξ d •
          genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
            (decide (Odd (degree' i))) d m (j + 1) +
          ξH * genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
            (decide (Odd (degree' i))) d m j =
          fundamentalSolutionTangentCoefficient B bulkSrc oddI cor (fun i => φ i)
            (fun i => decide (Odd (degree' i))) (qI i) d m (-(j : ℤ)) := by
        have h3 := eq_sub_iff_add_eq.mp h
        simpa [qI, famToFinsupp, starFam, constFam, bulkSrc, oddI] using h3
      exact h2
    rw [hCsmul]
    change equivariantDegreeTwoCharacter W ξ d •
        genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
          (decide (Odd (degree' i))) d m (j + 1) +
        ξH * genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
          (decide (Odd (degree' i))) d m j = _
    exact h'
  obtain ⟨qJ, hqloop, hqweight, hqdeJ⟩ :=
    constantSections_qde_transport (H := H) (D := D) (J := J) (I := Idx)
      (K := Fin N) (L := Fin (L0 + 1))
      idxEquiv equ.symm B bulk bulkSrc hbulk
      thetaJ thetaI htheta oddJ oddI hoddJ hoddI cor
      b (fun i => φ i) hbasis_eq degree degree' hdeg_eq
      (novikovCurveDegree W)
      (fun d => Polynomial.C (equivariantDegreeTwoCharacter W ξ d)) Xmul qI
      hloop hweight hqde_transport
  refine ⟨qJ, hqloop, ?_, ?_⟩
  · intro i
    simpa [thetaJ] using hqweight i
  · intro i d m j hm
    have hm' : ∀ k, oddJ k = true → m k ≤ 1 := by
      intro k hk
      rw [hoddJ_target] at hk
      exact hm k hk
    have h := hqdeJ i d m j hm'
    simpa [bulk, odd, ξH, hoddJ_target, Xmul, decide_odd_eq] using h

end HodgeAtoms


module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.antidiag
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.term_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.term
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient_public.fundamentalSolutionPolynomialCoefficient
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.coeff_term
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.coeff_incl
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.coeff_core

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

theorem masterFourierHat_coeff_term_expansion (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A))
        (hhom : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1))
        (hfin : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite)
        (hbulk : ∀ a q, q ≠ degI a →
            (((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) q = 0)
        (B : H ≃ₗ[A] Module.Dual A H)
        (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          ℕ → List H → Module.Dual A H),
        GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
        letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap
          (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
            (show AmpleRealDivisorClass (W[X.over,I]).left from
              (masterBlowup_left X.over I).symm ▸ ω))
        ∀ (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (m : J →₀ ℕ) (hm : monomialOddSquarefree e degI m),
  ∀ (e_1 : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
        effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
      (pI : ({a : {a : ℕ // 0 < a} // Even (degI a)} →₀ ℕ) ×
        ({a : {a : ℕ // 0 < a} // Even (degI a)} →₀ ℕ))
      (s : Finset {a : {a : ℕ // 0 < a} // Odd (degI a)}),
      pI ∈ Finset.antidiagonal (monomialEquiv e degI ⟨m, hm⟩).1 → s ∈ (monomialEquiv e degI ⟨m, hm⟩).2.powerset →
      @BorelLoopExpansionAtInfinity F _ (inferInstanceAs (MulAction ℂˣ F)) (inferInstanceAs (ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]))) ℂ _
        (oddMonomialSign degI ((monomialEquiv e degI ⟨m, hm⟩).2 \ s) s •
          equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
            (masterTarget_action_coordinates g) degI (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk e_1.1
            (bulkIndexExponent (pI.1, s))
            (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
              (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
                TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω))).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degI e_1.2 (pI.2, (monomialEquiv e degI ⟨m, hm⟩).2 \ s) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω))).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degI) (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin))))
        (fun i => (oddMonomialSign degI ((monomialEquiv e degI ⟨m, hm⟩).2 \ s) s *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.2, (monomialEquiv e degI ⟨m, hm⟩).2 \ s)).val) *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.1, s)).val)) •
          fundamentalSolutionPolynomialCoefficient B (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
            (fun a => decide (degree a % 2 = 1))
            (p e_1.2 (((monomialEquiv e degI).symm (pI.2, (monomialEquiv e degI ⟨m, hm⟩).2 \ s)).val)) e_1.1
            (((monomialEquiv e degI).symm (pI.1, s)).val) i) := by
  intro F A H J D b degree hb e degI w p hhom hfin hbulk B cor hB d m hm
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  set ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme :=
    (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω)) with hωY
  letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωY
  set mb := monomialEquiv e degI ⟨m, hm⟩ with hmb
  set hat := masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin with hhat
  set incl := rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
    (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
    (novikovCurveDegree (masterEquivariantTarget X I))
    ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
    degI with hincl
  set bulkI : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ :=
    fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1 with hbulkI
  set bulkJ : (Fin N ×ₗ ℕ) → BorelCohomologyRing F ℂ :=
    fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1 with hbulkJ
  set oddJ : (Fin N ×ₗ ℕ) → Bool := fun a => decide (degree (ofLex a).1 % 2 = 1) with hoddJdef
  set oddI : {a : ℕ // 0 < a} → Bool := fun a => decide (degI a % 2 = 1) with hoddIdef
  have hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2 := fun a => rfl
  have hU : ∀ mb' : BulkMonomialIndex degI,
      Finsupp.equivMapDomain e ((monomialEquiv e degI).symm mb').val =
        monomialIndexExponent degI mb' := by
    intro mb'
    rw [monomialEquiv_symm_val, equivMapDomain_equivMapDomain_symm]
  have hmbI : monomialIndexExponent degI mb = Finsupp.equivMapDomain e m := by
    rw [hmb]
    exact monomialIndexExponent_monomialEquiv e degI ⟨m, hm⟩
  intro e_1 pI s hpI hs
  rw [Finset.mem_powerset] at hs
  set u := ((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val with hu
  set v := ((monomialEquiv e degI).symm (pI.1, s)).val with hv
  have hbulkIdx : bulkIndexExponent (pI.1, s) = v.mapDomain e := by
    rw [hv, bulkIndexExponent_eq, ← monomialIndexExponent_eq, ← hU,
      Finsupp.equivMapDomain_eq_mapDomain]
  have huv : u + v = m := by
    ext j
    rw [← equivMapDomain_apply_eq e (u + v) j, ← equivMapDomain_apply_eq e m j,
      equivMapDomain_apply, Finsupp.add_apply, ← equivMapDomain_apply e u (e j),
      ← equivMapDomain_apply e v (e j), hu, hv, hU, hU, ← hmbI]
    rcases Nat.even_or_odd (degI (e j)) with ha | ha
    · rw [monomialIndexExponent_apply_even _ _ ha,
        monomialIndexExponent_apply_even _ _ ha, monomialIndexExponent_apply_even _ _ ha]
      have hpI' := Finset.mem_antidiagonal.mp hpI
      have hpt2 := congrArg (fun f => f ⟨e j, ha⟩) hpI'
      simp only [Finsupp.add_apply] at hpt2
      dsimp only
      omega
    · rw [monomialIndexExponent_apply_odd _ _ ha, monomialIndexExponent_apply_odd _ _ ha,
        monomialIndexExponent_apply_odd _ _ ha]
      by_cases h1 : (⟨e j, ha⟩ : {x : {a : ℕ // 0 < a} // Odd (degI x)}) ∈ s
      · have h2 : (⟨e j, ha⟩ : {x : {a : ℕ // 0 < a} // Odd (degI x)}) ∈ mb.2 := hs h1
        simp [Finset.mem_sdiff, h1, h2]
      · by_cases h2 : (⟨e j, ha⟩ : {x : {a : ℕ // 0 < a} // Odd (degI x)}) ∈ mb.2 <;>
          simp [Finset.mem_sdiff, h1, h2]
  have hvle : ∀ j, decide (degI (e j) % 2 = 1) = true → v j ≤ 1 := by
    intro j hj
    have hodd : Odd (degI (e j)) := Nat.odd_iff.mpr (of_decide_eq_true hj)
    have hmle := (monomialOddSquarefree_iff e degI m).mp hm j hodd
    have h2 : u j + v j = m j := by
      have hcc := congrArg (fun f => f j) huv
      simpa using hcc
    omega
  have hval : (oddMonomialSign degI (mb.2 \ s) s •
        equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
          (masterTarget_action_coordinates g) degI bulkI hbulk e_1.1
          (bulkIndexExponent (pI.1, s))
          (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
            (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
              TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degI e_1.2 (pI.2, mb.2 \ s) (incl hat))) =
      oddMonomialSign degI (mb.2 \ s) s •
        (monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u •
          equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
            (masterTarget_action_coordinates g) degI bulkI hbulk e_1.1 (v.mapDomain e)
            (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over)
              (masterFourierLoopOfInput X I r hr codimension g N b p e_1.2 u))) := by
    rw [masterFourierHat_coeff_incl X I r hr codimension g ω N b degree hb e w p hhom hfin hbulk B cor hB d m hm e_1.2 (pI.2, mb.2 \ s), hbulkIdx, ← hu]
    congr 1
    exact (congrArg _ (map_zsmul (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over))
      (monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u)
      (masterFourierLoopOfInput X I r hr codimension g N b p e_1.2 u))).trans (map_zsmul _ _ _)
  rw [hval]
  have hexp1 := borelLoopExpansionAtInfinity_zsmul F ℂ (oddMonomialSign degI (mb.2 \ s) s)
    (borelLoopExpansionAtInfinity_zsmul F ℂ
      (monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u)
      (masterFourierHat_coeff_term X I r hr codimension g ω N b degree hb e w p hhom hfin hbulk B cor hB d m hm e_1.1 e_1.2 u v hvle))
  have hseq : (fun i => (oddMonomialSign degI (mb.2 \ s) s *
        monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u *
        monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) v) •
      fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
        (fun a => decide (degree a % 2 = 1)) (p e_1.2 u) e_1.1 v i) =
    (fun i => oddMonomialSign degI (mb.2 \ s) s •
      monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u •
      monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) v •
      fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
        (fun a => decide (degree a % 2 = 1)) (p e_1.2 u) e_1.1 v i) := by
    funext i
    simp only [smul_smul, mul_assoc]
  exact hseq ▸ hexp1

end HodgeAtoms

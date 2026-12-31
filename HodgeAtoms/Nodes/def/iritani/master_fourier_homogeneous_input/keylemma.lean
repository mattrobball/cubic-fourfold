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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.coeff_term
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.coeff_core
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.coeff_term_expansion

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


/-- Key lemma: the coefficient of `M (incl (hat p))` at a monomial expands at
infinity to the epsilon sign times the tangent coefficient of `p`. -/
@[blueprint "master_fourier_hat_coeff_expansion"]
theorem masterFourierHat_coeff_expansion (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
          BorelLoopExpansionAtInfinity F ℂ
            (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
              (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
                TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
                (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
                  (show AmpleRealDivisorClass (W[X.over,I]).left from
                    (masterBlowup_left X.over I).symm ▸ ω))).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degI d (monomialEquiv e degI ⟨m, hm⟩)
              ((equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
                (masterTarget_action_coordinates g)
                (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
                  (show AmpleRealDivisorClass (W[X.over,I]).left from
                    (masterBlowup_left X.over I).symm ▸ ω)) degI
                (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk)
                (rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
                  (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
                  (novikovCurveDegree (masterEquivariantTarget X I))
                  ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
                    (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
                      (show AmpleRealDivisorClass (W[X.over,I]).left from
                        (masterBlowup_left X.over I).symm ▸ ω))).comp
                    (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
                  degI
                  (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin))))
            (fun i => monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
              fundamentalSolutionTangentCoefficient B
                (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
                (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
                (fun a => decide (degree a % 2 = 1)) p d m i) := by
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
  have hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2 := fun a => rfl
  have hU : ∀ mb' : BulkMonomialIndex degI,
      Finsupp.equivMapDomain e ((monomialEquiv e degI).symm mb').val =
        monomialIndexExponent degI mb' := by
    intro mb'
    rw [monomialEquiv_symm_val, equivMapDomain_equivMapDomain_symm]
  set bulkI : {a : ℕ // 0 < a} → BorelCohomologyRing F ℂ :=
    fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1 with hbulkI
  set bulkJ : (Fin N ×ₗ ℕ) → BorelCohomologyRing F ℂ :=
    fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1 with hbulkJ
  set oddJ : (Fin N ×ₗ ℕ) → Bool := fun a => decide (degree (ofLex a).1 % 2 = 1) with hoddJdef
  set oddI : {a : ℕ // 0 < a} → Bool := fun a => decide (degI a % 2 = 1) with hoddIdef
  obtain ⟨a2, hlam⟩ := borelLambda_degree_two F ℂ
  have hoddT : ∀ j, oddI (e j) = oddJ j := by
    intro j
    show decide (degI (e j) % 2 = 1) = decide (degree (ofLex j).1 % 2 = 1)
    rw [hdegI (e j), Equiv.symm_apply_apply]
    congr 2
    show (degree j.1 + 2 * j.2) % 2 = degree j.1 % 2
    omega
  have hm_odd : ∀ j, oddJ j = true → m j ≤ 1 := by
    intro j hj
    have hj2 : degree j.1 % 2 = 1 := of_decide_eq_true hj
    have hodd : Odd (degI (e j)) := by
      rw [Nat.odd_iff, hdegI (e j), Equiv.symm_apply_apply]
      omega
    exact (monomialOddSquarefree_iff e degI m).mp hm j hodd
  have hoddmem : ∀ (w : J →₀ ℕ) (a : {a : ℕ // 0 < a}) (ha : Odd (degI a)),
      (⟨a, ha⟩ : {x : {a : ℕ // 0 < a} // Odd (degI x)}) ∈
          (monomialEquivForward e degI w).2 ↔
        (Finsupp.equivMapDomain e w) a ≠ 0 := by
    intro w a ha
    simp only [monomialEquivForward_eq, Finset.mem_subtype, Finset.mem_filter,
      Finsupp.mem_support_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩
  have hsupp : ∀ mb' : BulkMonomialIndex degI,
      (monomialEquivForward e degI (((monomialEquiv e degI).symm mb').val)).2 = mb'.2 := by
    intro mb'
    ext ⟨a, ha⟩
    rw [hoddmem, hU, monomialIndexExponent_apply_odd _ _ ha]
    by_cases hmem : (⟨a, ha⟩ : {x : {a : ℕ // 0 < a} // Odd (degI x)}) ∈ mb'.2 <;>
      simp [hmem]
  have hweights : (fun j => if oddJ j then (1 : ℤ) else 0) =
      (fun j => if decide (degI (e j) % 2 = 1) then (1 : ℤ) else 0) := by
    funext j
    rw [← hoddT j]
  have hsign : ∀ (u v : J →₀ ℕ), u + v = m →
      monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m *
        bulkKoszulSign (fun j => if decide (degI (e j) % 2 = 1) then (1 : ℤ) else 0)
          (u.toMultiset.sort ++ v.toMultiset.sort).get =
      monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u *
        monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) v *
        oddMonomialSign degI (monomialEquivForward e degI u).2
          (monomialEquivForward e degI v).2 := by
    intro u v huv
    have h := monomialEpsilonSign_mul_bulkKoszulSign_eq_oddMonomialSign u v
      (show monomialOddSquarefree e degI (u + v) by rw [huv]; exact hm)
    rwa [huv] at h
  have hreindex : ∀ (e_1 : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
        effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (i : ℤ),
      (∑ pI ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
        (oddMonomialSign degI (mb.2 \ s) s *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
            (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val) *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
            (((monomialEquiv e degI).symm (pI.1, s)).val)) •
        fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
          (fun a => decide (degree a % 2 = 1))
          (p e_1.1 (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val)) e_1.2
          (((monomialEquiv e degI).symm (pI.1, s)).val) i) =
      ∑ uv ∈ Finset.antidiagonal m,
        (oddMonomialSign degI (monomialEquivForward e degI uv.1).2
            (monomialEquivForward e degI uv.2).2 *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) uv.1 *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) uv.2) •
        fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
          (fun a => decide (degree a % 2 = 1)) (p e_1.1 uv.1) e_1.2 uv.2 i := by
    intro e_1 i
    rw [sum_antidiagonal_monomialEquiv e degI
      (fun u v => (oddMonomialSign degI (monomialEquivForward e degI u).2
            (monomialEquivForward e degI v).2 *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) u *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) v) •
        fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
          (fun a => decide (degree a % 2 = 1)) (p e_1.1 u) e_1.2 v i) m hm]
    refine Finset.sum_congr rfl fun pI _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hsupp (pI.2, mb.2 \ s), hsupp (pI.1, s)]
  rw [masterFourierHat_coeff_core X I r hr codimension g ω N b degree hb e w p hhom hfin hbulk B cor hB d m hm]
  have hsum := borelLoopExpansionAtInfinity_sum F ℂ (Finset.antidiagonal d) _ _
    (fun e_1 _ => borelLoopExpansionAtInfinity_sum F ℂ (Finset.antidiagonal mb.1) _ _
      (fun pI hpI => borelLoopExpansionAtInfinity_sum F ℂ mb.2.powerset _ _
        (fun s hs => masterFourierHat_coeff_term_expansion X I r hr codimension g ω N b degree hb e w p hhom hfin hbulk B cor hB d m hm e_1 pI s hpI hs)))
  have hseq : (fun i => monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
        fundamentalSolutionTangentCoefficient B bulkJ oddJ cor b
          (fun a => decide (degree a % 2 = 1)) p d m i) =
      (fun i => ∑ e_1 ∈ Finset.antidiagonal d, ∑ pI ∈ Finset.antidiagonal mb.1,
        ∑ s ∈ mb.2.powerset,
        (oddMonomialSign degI (mb.2 \ s) s *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
            (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val) *
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
            (((monomialEquiv e degI).symm (pI.1, s)).val)) •
        fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
          (fun a => decide (degree a % 2 = 1))
          (p e_1.2 (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val)) e_1.1
          (((monomialEquiv e degI).symm (pI.1, s)).val) i) := by
    funext i
    rw [fundamentalSolutionTangentCoefficient_eq_sum B bulkJ oddJ cor b
      (fun a => decide (degree a % 2 = 1)) p d m i hm_odd, hweights]
    simp only [Finset.smul_sum, ← smul_smul]
    have hswap : (∑ e_1 ∈ Finset.antidiagonal d, ∑ pI ∈ Finset.antidiagonal mb.1,
          ∑ s ∈ mb.2.powerset,
          (oddMonomialSign degI (mb.2 \ s) s *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val) *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.1, s)).val)) •
          fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
            (fun a => decide (degree a % 2 = 1))
            (p e_1.2 (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val)) e_1.1
            (((monomialEquiv e degI).symm (pI.1, s)).val) i) =
        ∑ e_1 ∈ Finset.antidiagonal d, ∑ pI ∈ Finset.antidiagonal mb.1,
          ∑ s ∈ mb.2.powerset,
          (oddMonomialSign degI (mb.2 \ s) s *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val) *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.1, s)).val)) •
          fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
            (fun a => decide (degree a % 2 = 1))
            (p e_1.1 (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val)) e_1.2
            (((monomialEquiv e degI).symm (pI.1, s)).val) i := by
      refine Finset.sum_bij' (fun e_1 _ => e_1.swap) (fun e_1 _ => e_1.swap) ?_ ?_ ?_ ?_ ?_
      · intro e_1 he_1
        rw [Finset.mem_antidiagonal] at he_1 ⊢
        show e_1.2 + e_1.1 = d
        rw [add_comm]
        exact he_1
      · intro e_1 he_1
        rw [Finset.mem_antidiagonal] at he_1 ⊢
        show e_1.2 + e_1.1 = d
        rw [add_comm]
        exact he_1
      · intro e_1 _
        rfl
      · intro e_1 _
        rfl
      · intro e_1 _
        rfl
    have h2 : ∀ e_1 : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
          effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap,
        (∑ uv ∈ Finset.antidiagonal m, monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
          bulkKoszulSign (fun j => if decide (degI (e j) % 2 = 1) then (1 : ℤ) else 0)
              (uv.1.toMultiset.sort ++ uv.2.toMultiset.sort).get •
          fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
            (fun a => decide (degree a % 2 = 1)) (p e_1.1 uv.1) e_1.2 uv.2 i) =
        ∑ pI ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
          (oddMonomialSign degI (mb.2 \ s) s *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val) *
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
              (((monomialEquiv e degI).symm (pI.1, s)).val)) •
          fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
            (fun a => decide (degree a % 2 = 1))
            (p e_1.1 (((monomialEquiv e degI).symm (pI.2, mb.2 \ s)).val)) e_1.2
            (((monomialEquiv e degI).symm (pI.1, s)).val) i := by
      intro e_1
      have hcoeff2 : (∑ uv ∈ Finset.antidiagonal m,
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
            bulkKoszulSign (fun j => if decide (degI (e j) % 2 = 1) then (1 : ℤ) else 0)
                (uv.1.toMultiset.sort ++ uv.2.toMultiset.sort).get •
            fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
              (fun a => decide (degree a % 2 = 1)) (p e_1.1 uv.1) e_1.2 uv.2 i) =
          ∑ uv ∈ Finset.antidiagonal m,
            (oddMonomialSign degI (monomialEquivForward e degI uv.1).2
                (monomialEquivForward e degI uv.2).2 *
              monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) uv.1 *
              monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) uv.2) •
            fundamentalSolutionPolynomialCoefficient B bulkJ oddJ cor b
              (fun a => decide (degree a % 2 = 1)) (p e_1.1 uv.1) e_1.2 uv.2 i := by
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [smul_smul, hsign uv.1 uv.2 (Finset.mem_antidiagonal.mp huv)]
        congr 1
        ring
      rw [hcoeff2, ← hreindex e_1 i]
    refine Eq.trans (Finset.sum_congr rfl fun e_1 _ => h2 e_1) ?_
    rw [← hswap]
    simp only [smul_smul, mul_assoc]

  exact hseq ▸ hsum
end HodgeAtoms

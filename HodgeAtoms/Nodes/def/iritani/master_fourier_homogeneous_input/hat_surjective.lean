module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.monomial_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api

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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A sign taken out twice of a loop polynomial written in coordinates disappears. -/
private theorem zsmul_sum_zsmul_of_sq {A I H : Type*} [CommRing A] [Ring H] [Module A H]
    (b : Module.Basis I A H) (s : ℤ) (hs : s * s = 1) (c : (I × ℕ) →₀ A) :
    (s • (s • c).sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2) =
      c.sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2 := by
  let φ : ((I × ℕ) →₀ A) →+ Polynomial H :=
    Finsupp.liftAddHom fun t => ((AddMonoidHom.mulRight (Polynomial.X ^ t.2)).comp
      (Polynomial.C : H →+* Polynomial H).toAddMonoidHom).comp
        (AddMonoidHom.mk' (fun a : A => a • b t.1) fun a₁ a₂ => add_smul a₁ a₂ _)
  have hφ : ∀ c : (I × ℕ) →₀ A,
      φ c = c.sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2 := fun _ => rfl
  rw [← hφ, ← hφ, map_zsmul, smul_smul, hs, one_smul]

/-- Every family of loop polynomials with the degrees of a homogeneous element of the completed
bulk module is the hat family of a positive input of that weight. -/
@[blueprint "master_fourier_hat_family_surjective"]
theorem masterFourierHatFamily_surjective (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
        (degI : {a : ℕ // 0 < a} → ℕ)
        (hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2)
        (w : ℤ)
        (f : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          BulkMonomialIndex degI → BorelLoopCohomologyRing F ℂ),
        (∀ q mb, f q mb ∈ (borelLoopIntegerGrading F).piece
          (w - novikovCurveDegree (masterEquivariantTarget X I) q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)) →
        (∀ d, wt d = novikovCurveDegree (masterEquivariantTarget X I) d) →
        ∃ p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A),
          FourierPositiveInputWeight wt θ degree w p ∧
          ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb = f q mb := by
  classical
  refine fun b degree hb e degI hdegI w f hf hwt => ?_
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  choose c hc hdeg using fun q mb =>
    exists_loop_coordinates_of_mem_piece (ComplexPoint W[X.over,I]) b degree hb (f q mb) _ (hf q mb)
  have hθ : ∀ a, (2 - (degree (e.symm a).1 : ℤ) - 2 * ((e.symm a).2 : ℤ)) = 2 - (degI a : ℤ) := by
    intro a
    rw [hdegI a]
    push_cast
    ring
  refine ⟨fun d m => if hm : monomialOddSquarefree e degI m then
      monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m • c d (monomialEquiv e degI ⟨m, hm⟩)
    else 0, ?_, ?_⟩
  · rw [fourierPositiveInputWeight_iff]
    refine ⟨fun d m hm => ?_, fun d m a z k hk => ?_⟩
    · obtain ⟨j, hj, hj1⟩ := hm
      refine dite_eq_right fun hsq => ?_
      have hodd : Odd (degI (e j)) := by
        have h1 := hθ (e j)
        rw [Equiv.symm_apply_apply] at h1
        rw [h1] at hj
        have h2 : Odd (degI (e j) : ℤ) := by
          have h3 := Odd.sub_even hj (even_two (α := ℤ))
          rw [show (2 : ℤ) - (degI (e j) : ℤ) - 2 = -(degI (e j) : ℤ) by ring] at h3
          exact odd_neg.1 h3
        exact_mod_cast h2
      exact absurd ((monomialOddSquarefree_iff e degI m).1 hsq j hodd) (not_le.2 hj1)
    · by_cases hsq : monomialOddSquarefree e degI m
      · rw [dite_eq_left hsq, Finsupp.smul_apply, Polynomial.coeff_smul] at hk
        have h1 := hdeg d (monomialEquiv e degI ⟨m, hsq⟩) a z k (right_ne_zero_of_smul hk)
        have h2 := monomialEquiv_symm_weight e degI
          (fun a => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) hθ (monomialEquiv e degI ⟨m, hsq⟩)
        rw [Equiv.symm_apply_apply] at h2
        have h3 := hwt d
        dsimp only at h2 ⊢
        linarith
      · rw [dite_eq_right hsq, Finsupp.zero_apply, Polynomial.coeff_zero] at hk
        exact absurd rfl hk
  · refine fun q mb => ?_
    refine (masterFourierHatFamily_eq X I r hr codimension g N b e degI _ q mb).trans ?_
    refine (congrArg _ (masterFourierLoopOfInput_eq X I r hr codimension g N b _ q _)).trans ?_
    beta_reduce
    rw [dite_eq_left ((monomialEquiv e degI).symm mb).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (hc q mb)
    generalize monomialEpsilonSign_gen : monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
      (((monomialEquiv e degI).symm mb).val) = s
    have hs : s * s = 1 := by
      rw [← monomialEpsilonSign_gen]
      exact monomialEpsilonSign_mul_self _ _ _
    exact zsmul_sum_zsmul_of_sq b s hs (c q mb)

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.of_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing

import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.exists
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.class_of_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api

public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- A common homogeneous source lift for the three divisor derivatives of a Fourier source word,
for any base degree-two cohomology class `ξ` and compatible additive weight `wt` vanishing on the
Laurent direction. -/
theorem comparison_divisor_derivative_word
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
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
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wtDeg := lat.1.2.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    let incl (l : Λ) : Λ × ℤ := (l, 0)
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Z := cn.1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let M := J →₀ ℕ
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → (L → M → LocalizedBorelLoopCohomology F ℂ) :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wtDeg l.1
    let lauDegree (l : Λ × ℤ) := wtDeg l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      let θ := bulk degree
      let input : ℤ → pos → rat → Prop := MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let XT := fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ
      let XB := fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree θ
      let ZB := fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree θ
      ∀ maps : FourierProjectionMaps G XT XB ZB r,
        CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
        ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
        (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
        ∀ wt : Λ × ℤ →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
        let ξX : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ := DirectSum.of _ 2 ξ
        let ξY : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ :=
          ordinaryCohomologyPullback ℂ (Point.continuousMap
            (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
        let ξZ : OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ :=
          ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
        ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
          ∀ (t : G.1 w), t.val = word 0 0 R →
          ∃ (dη : Λ × ℤ →+ ℂ) (p' : pos) (R' : rat) (t' : G.1 (w + 2)),
            (∀ l : Λ × ℤ, l.1 ∈ QW → dη l = wt l) ∧
            dη (0, (s : ℤ)) = -dη (incl (0, ![0, 1, -1])) ∧
            input (w + 2) p' R' ∧
            t'.val = word 0 0 R' ∧
            (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
              (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
              ∀ B cor, OrdinaryFundamentalSolutionInputs X B cor →
              ∀ τ, FourierCoefficientReindex la P.source.primary τ →
                maps.baseValue (w + 2) t' =
                  divisorVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor dη ξX τ
                    (maps.baseValue w t)) ∧
            (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
              (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
              ∀ B cor, OrdinaryFundamentalSolutionInputs Xt B cor →
              ∀ τ, FourierCoefficientReindex incl P.blowup.primary τ →
                maps.blowupValue (w + 2) t' =
                  divisorVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1) c deg B cor dη ξY τ
                    (maps.blowupValue w t)) ∧
            ∀ j : Fin (r - 1), let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
            (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
              (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
              ∀ B cor, OrdinaryFundamentalSolutionInputs Z B cor →
              ∀ τ, FourierCoefficientReindex scale (P.center j).primary τ →
                maps.centerValue j (w + 2) t' =
                  divisorVPrime Z θ (fun d => scale (ex.2.2 d))
                    (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) c deg B cor dη ξZ τ
                    (maps.centerValue j w t)) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  let : IsProjective X.over.hom := X.projective
  let : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  let : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  intro F A H J bulk Λ L D lat QW Ct wtDeg s stride sub incl la Xt cn Z ex M pos rat word
    chamber laurent chamberDegree lauDegree chow rationalize cl mk
    b one degree hone hdeg P hP θ input G XT XB ZB maps hmaps
    ξ χ hχ wt hwt_base hwt_laurent ξX ξY ξZ w p R hR t ht
  let gStd := masterDegenerationGeometryStandard g
  have hWdeg_eq : (equivariantCurveLattice ℂ X.over I r hr codimension
      (standardProjectiveLineScalingAction S) gStd).2.1.1 = QW :=
    (equivariantCurveLattice_independent X I r hr codimension gStd g).2.1
  obtain ⟨ζ, hwt_ζ, hkx, hkxt, hkz_fn⟩ :=
    exists_equivariantClass_of_weight X I r hr codimension gStd g h rfl
      ξ χ hχ wt hwt_base hwt_laurent
  let w4 := divisorChild4Weights X I r hr codimension gStd g
  have hw4_zero : w4.2.2 ζ = 0 := by
    have h0mem : (0 : Λ) ∈ (equivariantCurveLattice ℂ X.over I r hr codimension
        (standardProjectiveLineScalingAction S) gStd).2.1.1 := zero_mem _
    have h1 := hwt_ζ (0, 1) h0mem
    rw [hwt_laurent 1, map_zero, zero_add, Int.cast_one, one_mul] at h1
    exact h1.symm
  let dη : Λ × ℤ →+ ℂ := (w4.1 ζ).comp (AddMonoidHom.fst Λ ℤ)
  have hdη_apply : ∀ l : Λ × ℤ, dη l = w4.1 ζ l.1 := fun _ => rfl
  have hs_ne : s ≠ 0 := by
    have hnat := ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
    split_ifs at hnat <;> omega
  have hw4_aExp : w4.1 ζ (0, ![0, -1, 1]) = 0 := by
    have hchi := (divisorChild4Weights_chi_w X I r hr codimension gStd g ζ).2
    have hfst := divisorChild4Weights_fst X I r hr codimension gStd g ζ
    have hdiv_eq : w4.2.2 ζ = w4.1 ζ (0, ![0, -1, 1]) / (s : ℂ) := by
      dsimp only [w4, s]
      rw [hchi, hfst]
    rw [hw4_zero] at hdiv_eq
    exact (div_eq_zero_iff.mp hdiv_eq.symm).resolve_right (Nat.cast_ne_zero.mpr hs_ne)
  have hqVec_neg : ((0, ![0, 1, -1]) : Λ) = -((0, ![0, -1, 1]) : Λ) := by
    refine Prod.ext (neg_zero.symm) (funext fun idx => ?_)
    show ((![0, 1, -1] : Fin 3 → ℤ) idx) = -((![0, -1, 1] : Fin 3 → ℤ) idx)
    fin_cases idx <;> decide
  have hdη_q : dη (incl (0, ![0, 1, -1])) = 0 := by
    rw [hdη_apply, hqVec_neg, map_neg, hw4_aExp, neg_zero]
  have hdη_s : dη (0, (s : ℤ)) = -dη (incl (0, ![0, 1, -1])) := by
    rw [hdη_apply, map_zero, hdη_q, neg_zero]
  have hdη_eq_wt : ∀ l : Λ × ℤ, l.1 ∈ QW → dη l = wt l := by
    intro l hl
    have hl' : l.1 ∈ (equivariantCurveLattice ℂ X.over I r hr codimension
        (standardProjectiveLineScalingAction S) gStd).2.1.1 := by rwa [hWdeg_eq]
    have h1 := hwt_ζ l hl'
    rw [hw4_zero, mul_zero, add_zero] at h1
    exact h1.symm
  have hdη_curves : ∀ β : borelGeneratedCurveSubgroup W[X.over,I],
      dη (incl (MasterCurveCoordinate.finAddEquiv _
          (masterCurveCoordinates X.over I r hr codimension g
            (QuotientAddGroup.mk' (equivariantDivisorPairingKernel F (borelGeneratedCurveSubgroup W[X.over,I])) β)))) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximation F 2) ℂ 2 ζ).hom
            (integralToComplexHomology (borelApproximation F 2) 2 β.val) := by
    intro β
    rw [hdη_apply]
    change w4.1 ζ (MasterCurveCoordinate.finAddEquiv _
        (masterCurveCoordinates X.over I r hr codimension g (QuotientAddGroup.mk β))) = _
    rw [show w4.1 ζ = (divisorChild4Weights X I r hr codimension gStd g).1 ζ from rfl,
      divisorChild4Weights_fst X I r hr codimension gStd g ζ]
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    exact masterNumericalCharacter_mk W[X.over,I] ζ
      (masterNumericalPairingKernel X.over I r hr codimension g ζ) β
  obtain ⟨p', R', t', hR', ht', hslice⟩ :=
    masterFourierHomogeneousInput_divisor_derivative X I r hr codimension g ω h N
      b one degree hone hdeg P maps hmaps w p R ζ dη hdη_curves hR
  have hdiv := completedFourierProjections_divisor_derivative_of_inputs X I r hr codimension
    g ω h N b one degree hone hdeg P hP maps hmaps
    w (w + 2) p p' R R' ζ dη hdη_curves hdη_s hR hR' hslice t t' ht ht'
  let kir := equivariantRestrictionMaps g h cn.2.2.2.2.2.2.2.2.2.2.2.2 r hr
  have hDX_eq : DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ζ) = ξX :=
    congrArg (DirectSum.of _ 2) hkx
  have hDXt_eq : DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ζ) = ξY := hkxt
  have hDZ_eq : DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ζ) = ξZ := by
    obtain ⟨_, hkz_eq⟩ := hkz_fn ξZ rfl
    exact hkz_eq.symm
  refine ⟨dη, p', R', t', hdη_eq_wt, hdη_s, hR', ht', ?_, ?_, ?_⟩
  · intro K c deg hc B cor hIn τ hτ
    have h1 := hdiv.1 c deg hc B cor hIn τ hτ
    rwa [hDX_eq] at h1
  · intro K c deg hc B cor hIn τ hτ
    have h1 := hdiv.2.1 c deg hc B cor hIn τ hτ
    rwa [hDXt_eq] at h1
  · intro j scale K c deg hc B cor hIn τ hτ
    funext l m
    have h1 := hdiv.2.2 j c deg hc B cor hIn τ hτ l m
    rw [hDZ_eq, hdη_q, zero_mul, zero_smul, sub_zero] at h1
    exact h1

end HodgeAtoms

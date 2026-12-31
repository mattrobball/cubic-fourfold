module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.GroupAction.Embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.stage_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.operator.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped DirectSum Classical MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The Novikov quantum differential equation for the genus-zero fundamental solution `M_Y(τ)`
(ordinary theory, Iritani §2.3 eq. (2.6) third line) and `M_W(τ)` (T-equivariant theory on the
master space `W`, Iritani §2.4):
* For a smooth connected projective complex variety `Y` with the quantum D-module of
  `quantumDModule` and ordinary fundamental solution `M_Y(τ)` extended to `H^*(Y)[z][[Q,τ]]` with
  coefficients on the left, every `(Q^d τ^m)`-coefficient of `M_Y(τ)f` is a Laurent polynomial in
  `z`, `M_Y(τ) ∘ ∇_{ξQ∂_Q} = (ξQ∂_Q + z⁻¹ C_ξ^cl) ∘ M_Y(τ)` on `H^*(Y)[z][[Q,τ]]`, and
  equivalently `z ξQ∂_Q M_Y(τ) = M_Y(τ) ∘ C_ξ(τ) - C_ξ^cl ∘ M_Y(τ)` for every `ξ ∈ H²(Y;ℂ)`.
* Equivariantly, for the master space `W` with its torus `T` and equivariant quantum D-module
  `masterEquivariantQuantumDModule`, `M_W(τ) ∘ ∇_{ξQ∂_Q} = (ξQ∂_Q + z⁻¹ C_ξ^cl) ∘ M_W(τ)` and
  `z ξQ∂_Q M_W(τ) = M_W(τ) ∘ C_ξ(τ) - C_ξ^cl ∘ M_W(τ)` for every `ξ ∈ H_T²(W;ℂ)`. -/
@[blueprint "fundamental_solution_novikov_qde"]
theorem fundamentalSolutionNovikovQDE :
    (∀ (Y : SmoothProjectiveComplexVariety)
        (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
        (hA : IsAmple Y.scheme A) (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ)
        (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))),
      let N := TopologicalSpace.dim Y.over.left
      letI : SmoothOfRelativeDimension N Y.over.hom :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
      letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
      letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Y.structureMap)
      letI : SecondCountableTopology (ComplexPoint Y.over) :=
        ComplexPoint.secondCountableTopology Y.over
      let J := Fin (L + 1)
      let TY := TopCat.of (ComplexPoint Y.over)
      let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let D := effectiveNumericalCurveClasses Y.structureMap
      let g := novikov_ring.actualNovikovGrading Y.over N
      let dτ : J → ℤ := fun i => 2 - (deg i : ℤ)
      let ε : J → ZMod 2 := fun i => (deg i : ZMod 2)
      let QDM := quantumDModule Y A hA L φ deg hφ hunit
      have hT : QDM.1 = actualZBulkSeriesRing Y A hA L φ deg hφ hunit :=
        (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm
      let V := J → QDM.1
      let star : V →+ V →+ V := QDM.2.1
      let nablaQ := QDM.2.2.2.2.2.2.1
      let ω : AmpleRealDivisorClass Y.scheme :=
        ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩
      letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal Y.structureMap ω
      let compareQ (n : ℕ) :
          ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) ≃ₗ[ℚ]
            Singular.Cohomology ℚ TY n :=
        (cochainModelComparison ℚ TY n).symm.toLinearEquiv
      let φC (j : J) : H :=
        DirectSum.map (rationalToComplexCohomology TY)
          (DirectSum.congrLinearEquiv (fun n => (compareQ n).symm) (φ j))
      let odd (j : J) : Bool := decide (Odd (deg j))
      let coeffs (f : V) (d : D) (m : J →₀ ℕ) : (J × ℕ) →₀ ℂ :=
        if TauCeti.OddSquarefree ε m then
          ∑ j : J,
            let fj : actualZBulkSeriesRing Y A hA L φ deg hφ hunit := hT ▸ f j
            ∑ w ∈ actualZBulkSeriesRingWeights Y A hA L φ deg hφ hunit fj,
              let diff : ℤ := w - g d - Finsupp.weight dτ m
              if 0 ≤ diff ∧ diff % 2 = 0 then
                let k : ℕ := (diff / 2).toNat
                let evenM : {i : J // Even (deg i)} →₀ ℕ :=
                  Finsupp.ofSupportFinite (fun i => m i.1)
                    (Set.finite_univ.subset (Set.subset_univ _))
                let oddS : Finset {i : J // Odd (deg i)} :=
                  Finset.univ.filter (fun i => m i.1 ≠ 0)
                Finsupp.single (j, k)
                  (actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w
                    ((k, d), (evenM, oddS)) fj)
              else 0
        else 0
      let C₂ := TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
      let lift₂ (ξ : C₂) : V :=
        quantumDModuleDegreeTwoLift Y A hA L φ deg hφ hunit ξ
      let numPair := Classical.choose (numericalPairing Y.over N).2
      ∀ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
        OrdinaryFundamentalSolutionInputs Y B cor →
        let Mapply (f : V) (d : D) (m : J →₀ ℕ) (i : ℤ) : H :=
          fundamentalSolutionTangentCoefficient B φC odd cor φC odd (coeffs f) d m i
        (∀ (f : V) (d : D) (m : J →₀ ℕ),
          (Function.support (fun i : ℤ => Mapply f d m i)).Finite) ∧
        ∀ (ξ : C₂),
          let ξH : H := DirectSum.of _ 2 ξ
          (∀ (f : V) (d : D) (m : J →₀ ℕ) (i : ℤ),
            Mapply (nablaQ ξ f) d m (i + 1) =
              numPair ξ d.1 • Mapply f d m i + ξH * Mapply f d m (i + 1)) ∧
          (∀ (a : J) (d : D) (m : J →₀ ℕ) (r : ℕ),
            numPair ξ d.1 • genusZeroFundamentalSolution B φC odd cor (φC a) (odd a) d m (r + 1) =
              Mapply (star (lift₂ ξ) (Pi.single a 1)) d m (-(r : ℤ)) -
                ξH * genusZeroFundamentalSolution B φC odd cor (φC a) (odd a) d m r)) ∧
    (∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
        [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
        (g : degenerationGeometry X.over I
          ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
            projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
        (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
        (degree : Fin (L + 1) → ℕ),
      let W := masterEquivariantTarget X I
      letI := masterTargetModObj g
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
      ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
        (hunit : φ 0 = 1) (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0),
      let QDM := masterEquivariantQuantumDModule X I g ω degree φ hunit hhomog
      let M₀ := QDM.1
      have hM₀ : M₀ = equivariantQuantumDModuleCarrier W ω degree := by
        dsimp only [M₀, QDM, masterEquivariantQuantumDModule, equivariantQuantumDModule]
      let nablaQ := QDM.2.2.2.1
      let D := ↥(effectiveNumericalCurveClasses W.structureMap)
      letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
      let Idx := {a : ℕ // 0 < a}
      let bulk := equivariantBulkClass W φ
      let bulkOdd := equivariantBulkOdd degree
      let basisOdd (j : Fin (L + 1)) : Bool := decide (Odd (degree j))
      let famToFinsupp (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
          (d : D) (m : Idx →₀ ℕ) : (Fin (L + 1) × ℕ) →₀ Polynomial ℂ :=
        (f d m).support.sum fun k =>
          ∑ j : Fin (L + 1), Finsupp.single (j, k) (φ.repr ((f d m).coeff k) j)
      ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W pairing correlator →
        let MapplyFam (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
            (d : D) (m : Idx →₀ ℕ) (i : ℤ) : H :=
          fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator φ basisOdd
            (famToFinsupp f) d m i
        let Mapply (f : M₀) (d : D) (m : Idx →₀ ℕ) (i : ℤ) : H :=
          MapplyFam (equivariantQuantumDModuleCoeff W ω degree (hM₀ ▸ f)) d m i
        ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2),
          let ξH : H :=
            DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
          let char := equivariantDegreeTwoCharacter W ξ
          (∀ (f : M₀) (d : D) (m : Idx →₀ ℕ) (i : ℤ),
            Mapply (nablaQ ξ f) d m (i + 1) =
              char d • Mapply f d m i + ξH * Mapply f d m (i + 1)) ∧
          (∀ (a : Fin (L + 1)) (d : D) (m : Idx →₀ ℕ) (r : ℕ),
            let constFam : EquivariantConnection.Family (ComplexPoint W.over) D Idx :=
              fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ a) else 0
            char d • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m (r + 1) =
              MapplyFam (EquivariantConnection.star pairing (equivariantBulkDegree degree)
                (fun t => bulk t (equivariantBulkDegree degree t)) correlator 2 ξ constFam)
                d m (-(r : ℤ)) -
                ξH * genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m r)) := by
  exact ⟨ordinaryFundamentalSolutionNovikovQDE,
    fun X I _ _ g ω {_} degree φ hu hh B cor hIn ξ =>
      equivariantNovikovOperator_of_columns X I g ω degree φ hu hh B cor hIn ξ
        (equivariantNovikovDivisorColumn X I g ω degree φ hu hh B cor hIn ξ)⟩

end HodgeAtoms

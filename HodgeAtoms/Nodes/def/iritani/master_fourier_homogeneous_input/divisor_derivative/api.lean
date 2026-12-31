module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantQuantumDModuleCarrier
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaTheta.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantQuantumDModuleCarrier
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.EquivariantConnection
open scoped MonObj DirectSum

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}

/-- The defining value of the equivariant degree-two character. -/
theorem equivariantDegreeTwoCharacter_apply
    (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    equivariantDegreeTwoCharacter Y ξ d =
      letI : IsLocallyNoetherian Y.over.left :=
        inferInstanceAs (IsLocallyNoetherian Y.scheme)
      letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Y.structureMap)
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
        inferInstance
      letI : SecondCountableTopology (ComplexPoint Y.over) :=
        ComplexPoint.secondCountableTopology Y.over
      Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion (ComplexPoint Y.over) 2) 2).hom ξ) d.1 := by
  rfl

section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

/-- The divisor-direction formula of the equivariant quantum connection in terms of the
chosen realization of the geometric fundamental-solution inputs. -/
theorem equivariantQuantumConnectionFormulas_nablaQ
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
      (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (hhomog : ∀ j k, k ≠ degree j → φ j k = 0)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2),
      letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
        effectiveCurveAntidiagonal Y.structureMap ω
      let realization := (geometricBorelFundamentalSolutionRealization Y action).2
      (equivariantQuantumConnectionFormulas Y action ω degree φ hhomog).2.2 ξ =
        EquivariantConnection.nablaQ realization.choose (equivariantBulkDegree degree)
          (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
          realization.choose_spec.choose ξ (equivariantDegreeTwoCharacter Y ξ) := by
  intro ω L degree φ hhomog ξ
  rfl

/-- The chosen `nablaQ` operator of the equivariant quantum D-module acts by the
connection formula. -/
theorem equivariantQuantumDModule_nablaQ_coeff
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
      (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
      (hunit : φ 0 = 1) (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
      (x : (equivariantQuantumDModule Y action ω degree (fun j => φ j) ⟨φ, rfl⟩ hhomog).1),
      equivariantQuantumDModuleCoeff Y ω degree
          ((equivariantQuantumDModule Y action ω degree (fun j => φ j) ⟨φ, rfl⟩ hhomog).2.2.2.1 ξ x) =
        (equivariantQuantumConnectionFormulas Y action ω degree (fun j => φ j) hhomog).2.2 ξ
          (equivariantQuantumDModuleCoeff Y ω degree x) := by
  classical
  intro ω L degree φ hunit hhomog ξ x
  exact ((equivariantQuantumConnection_existsUnique Y action ω degree (fun j => φ j)
    ⟨φ, rfl⟩ hhomog).2.2 ξ).choose_spec.1 x

end

/-- The chosen `nablaQ` operator of the master equivariant quantum D-module acts by the
connection formula. -/
theorem masterEquivariantQuantumDModule_nablaQ_coeff
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
        projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : Module (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint (masterEquivariantTarget X I).over) ℂ)).toRingHom
    ∀ (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
      (degree : Fin (L + 1) → ℕ)
      (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ))
      (hunit : φ 0 = 1)
      (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint (masterEquivariantTarget X I).over) 2)
      (x : (masterEquivariantQuantumDModule X I g ω degree φ hunit hhomog).1),
      equivariantQuantumDModuleCoeff (masterEquivariantTarget X I) ω degree
          ((masterEquivariantQuantumDModule X I g ω degree φ hunit hhomog).2.2.2.1 ξ x) =
        (equivariantQuantumConnectionFormulas (masterEquivariantTarget X I)
          (masterTarget_action_coordinates g) ω degree (fun j => φ j) hhomog).2.2 ξ
          (equivariantQuantumDModuleCoeff (masterEquivariantTarget X I) ω degree x) := by
  intro ω L degree φ hunit hhomog ξ x
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  exact ((equivariantQuantumConnection_existsUnique (masterEquivariantTarget X I)
    (masterTarget_action_coordinates g) ω degree (fun j => φ j) ⟨φ, rfl⟩
    hhomog).2.2 ξ).choose_spec.1 x

/-- For a homogeneous coefficient family of total degree `w`, the coefficients of
`z∇_{ξQ∂_Q}` are homogeneous of total degree `w + 2`. -/
theorem nablaQ_mem_borelLoopIntegerDegree
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ} (degree : Fin (L + 1) → ℕ)
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (w : ℤ)
    (f : EquivariantConnection.Family (ComplexPoint Y.over)
      ↥(effectiveNumericalCurveClasses Y.structureMap) Idx)
    (hf : ∀ (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
      f d m ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
        (w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m)) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : ↥(effectiveNumericalCurveClasses Y.structureMap) → ℕ →
        List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
        (d : ↥(effectiveNumericalCurveClasses Y.structureMap)) (m : Idx →₀ ℕ),
        EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
          (fun j => equivariantBulkClass Y φ j (equivariantBulkDegree degree j))
          correlator ξ (equivariantDegreeTwoCharacter Y ξ) f d m ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
            (w + 2 - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  intro pairing correlator hinputs ξ d m
  have hodd_eq : (fun j : Idx => decide (Odd (equivariantBulkDegree degree j))) =
      equivariantBulkOdd degree := by
    funext j
    exact (equivariantBulkOdd_apply degree j).symm
  have hX_mul_mem : ∀ (L : ℤ) (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ),
      p ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) L →
      Polynomial.X * p ∈
        borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) (L + 2) := by
    intro L p hp
    rw [mem_borelLoopIntegerDegree_iff] at hp ⊢
    intro n k hk
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.coeff_X_mul]
      apply hp n k
      intro h
      apply hk
      push_cast
      linarith
  unfold EquivariantConnection.nablaQ EquivariantConnection.star
  rw [hodd_eq]
  apply (borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over) _).add_mem
  · rw [x_mul_smul]
    have hmem := hf d m
    have hX := hX_mul_mem _ _ hmem
    have hsc := (borelLoopIntegerDegree (R := ℂ) (ComplexPoint Y.over)
      ((w - novikovCurveDegree Y d - equivariantBulkMonomialWeight degree m) + 2)).smul_mem
      (equivariantDegreeTwoCharacter Y ξ d) hX
    convert hsc using 2
    ring
  · have h := gradedStar_mem_borelLoopIntegerDegree Y ω degree φ w f hf
      pairing correlator hinputs 2 ξ d m
    exact h

end HodgeAtoms

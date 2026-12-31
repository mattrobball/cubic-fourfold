module

public import HodgeAtoms.Nodes.change.«bf02a1598ebfa9f7b92ec05b».shift_module_action
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import all HodgeAtoms.Nodes.change.«bf02a1598ebfa9f7b92ec05b».shift_module_action
import all HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani_actual_inverse_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The `R[λ, z]`-algebra structure on `H^*_{T×ℂˣ}(Y; R)` sends the equivariant parameter `λ`
(true) to the constant polynomial with coefficient the equivariant parameter `λ` in Borel
cohomology. -/
theorem borelLoopAlgebra_algebraMap_X_true {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) (MvPolynomial.X true) =
      Polynomial.C (borelLambda Y R) :=
  borelLoopParamCenterHom_X_true Y _

/-- The definition of an equivariant shift action, unfolded into its six clauses. -/
theorem isEquivariantShiftAction_iff
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ)
    (shift inverseShift :
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      masterQuantumCarrier X I g ω degree →
        gradedNovikovBulkCompletion ℂ
          (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
          ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
            localizedBorelLoopDegree_isInternal (ComplexPoint (masterEquivariantTarget X I).over) ℂ⟩
          (↥(effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap))
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (AddSubmonoid.subtype (effectiveNumericalCurveClasses
              (masterEquivariantTarget X I).structureMap)))
          (equivariantBulkDegree degree))
    (ρ : masterEquivariantNovikovAlgebra X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω) →+*
      Module.End ℂ (masterQuantumCarrier X I g ω degree)) :
    IsEquivariantShiftAction X I r hr hcodim g ω degree shift inverseShift ρ ↔
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let F := ComplexPoint (masterEquivariantTarget X I).over
  let M := ↥(effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
  let deg : M →+ ℤ := novikovCurveDegree (masterEquivariantTarget X I)
  let wt : M →+ ℝ := (ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
    (AddSubmonoid.subtype (effectiveNumericalCurveClasses
      (masterEquivariantTarget X I).structureMap))
  let d := equivariantBulkDegree degree
  let coeff (q : M) (mb) (x : masterQuantumCarrier X I g ω degree) :
      BorelLoopCohomologyRing F ℂ :=
    gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F) M deg wt d
      q mb x
  let monomial : Multiplicative (masterEquivariantEffectiveMonoid X.over I r hr hcodim g × ℕ) →*
      masterEquivariantNovikovAlgebra X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω) :=
    gradedLoopNovikovMonomial ℂ _ _
  let incl := masterQuantumCarrierToLocalization X I g ω degree
  (∀ (c : ℂ) x, ρ (algebraMap ℂ _ c) x = c • x) ∧
  (∀ q mb x, coeff q mb (ρ (monomial (.ofAdd (0, 1))) x) = Polynomial.X * coeff q mb x) ∧
  (∀ (δ : M) (v : masterEquivariantEffectiveMonoid X.over I r hr hcodim g),
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    v.1 = (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim _ g).1.2.1
      (masterBlowupCurveEquiv X.over I δ.1) →
    ∀ q mb x, coeff q mb (ρ (monomial (.ofAdd (v, 0))) x) =
      ∑ᶠ p : {p : M // p + δ = q}, coeff p.val mb x) ∧
  (∀ v : masterEquivariantEffectiveMonoid X.over I r hr hcodim g, v.1 = (0, ![0, 0, 1]) →
    ∀ x, incl (ρ (monomial (.ofAdd (v, 0))) x) = shift x) ∧
  (∀ v : masterEquivariantEffectiveMonoid X.over I r hr hcodim g, v.1 = (0, ![1, 0, -1]) →
    ∀ x, incl (ρ (monomial (.ofAdd (v, 0))) x) = inverseShift x) ∧
  ∀ (w : ℤ) (x : masterQuantumCarrier X I g ω degree) (q : M) (mb), ∃ c : ℝ,
    ∀ p : masterEquivariantNovikovAlgebra X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω),
      (∀ w' v, w' ≠ w → totalDegreeNovikovCompletion.coefficient _ _ _ w' v p = 0) →
      (∀ v, masterEquivariantEnergy X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) v.1 < c →
        totalDegreeNovikovCompletion.coefficient _ _ _ w v p = 0) →
      coeff q mb (ρ p x) = 0 :=
  Iff.rfl

/-- The infinity-line coordinate of the master blowup: the embedded class of the line at
infinity has ordinary equivariant coordinate `(0, 1, 0, 0)`. -/
theorem masterEffectiveOrdinaryCoordinate_masterRationalInfinityLine :
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
      (masterRationalInfinityLine X I r hr hcodim g)).val = (0, ![1, 0, 0]) := by
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  rw [HodgeAtoms.masterEffectiveOrdinaryCoordinate_val]
  exact (HodgeAtoms.masterInfinityLineClass_exists X I r hr hcodim g).choose_spec

end HodgeAtoms

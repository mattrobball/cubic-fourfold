module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.change.«6e340bac98ba7253a5cf4982_public».masterEquivariantEffectiveMonoid
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantQuantumDModuleCarrier
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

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

/-- The carrier `M₀` of the equivariant quantum D-module of the master blowup. -/
abbrev masterQuantumCarrier
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ) : ModuleCat ℂ :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  equivariantQuantumDModuleCarrier (masterEquivariantTarget X I) ω degree

local notation "F[" X ", " I "]" => ComplexPoint (masterEquivariantTarget X I).over
local notation "D[" X ", " I "]" =>
  effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap
local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Energy[X, I, ω] degree

/-- The canonical map `M₀ → M₀^loc`: the inclusion of the polynomial-loop series into the series
with coefficients localized at the homogeneous nonzero elements of `ℂ[λ, z]`. -/
def masterQuantumCarrierToLocalization
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterQuantumCarrier X I g ω degree →ₗ[ℂ] C[X, I, ω, equivariantBulkDegree degree] :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree (masterEquivariantTarget X I))
    Energy[X, I, ω] (equivariantBulkDegree degree)

/-- The defining equation of the inclusion `M₀ → M₀^loc`: it is the polynomial-loop lattice
inclusion. -/
theorem masterQuantumCarrierToLocalization_eq
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterQuantumCarrierToLocalization X I g ω degree =
      rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree (masterEquivariantTarget X I))
        Energy[X, I, ω] (equivariantBulkDegree degree) := by
  rfl

/-- A `ℂ`-linear action of `ℂ[z][[NEN^T(W)]]` on the equivariant quantum D-module `M₀` of `W`
extends two given operators `M₀ → M₀^loc` when a complex number acts as that scalar, `z` acts
by multiplication, the monomial of
`δ ∈ NEN(W)` acts by multiplication by `Q_W^δ`, the monomials `S` and `x S⁻¹` act by the two
operators (which hence preserve `M₀`), and in each total degree the action is continuous for the
energy completion. -/
@[blueprint "is_equivariant_shift_action"]
def IsEquivariantShiftAction
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ)
    (shift inverseShift :
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      masterQuantumCarrier X I g ω degree → C[X, I, ω, equivariantBulkDegree degree])
    (ρ : masterEquivariantNovikovAlgebra X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) →+*
      Module.End ℂ (masterQuantumCarrier X I g ω degree)) : Prop :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let F := ComplexPoint (masterEquivariantTarget X I).over
  let M := ↥(effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
  let deg : M →+ ℤ := novikovCurveDegree (masterEquivariantTarget X I)
  let wt : M →+ ℝ := Energy[X, I, ω]
  let d := equivariantBulkDegree degree
  let coeff (q : M) (mb) (x : masterQuantumCarrier X I g ω degree) :
      BorelLoopCohomologyRing F ℂ :=
    gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F) M deg wt d
      q mb x
  let monomial : Multiplicative (masterEquivariantEffectiveMonoid X.over I r hr hcodim g × ℕ) →*
      masterEquivariantNovikovAlgebra X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) :=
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
      coeff q mb (ρ p x) = 0

end HodgeAtoms

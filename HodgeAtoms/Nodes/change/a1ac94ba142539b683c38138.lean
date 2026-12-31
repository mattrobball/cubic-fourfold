module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantQuantumDModuleCarrier
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The equivariant quantum D-module `QDM_T(W)` of the master blowup `W = Bl_{Z × {0}}(X × ℙ¹)`: the
genus-zero `T`-equivariant quantum D-module of `W` with its lifted `T = ℂˣ`-action, for an ample
class `ω` and a homogeneous basis `φ` of `H_T^*(W)` over `H_T^*(pt)` with first element `1`. -/
@[blueprint "change.a1ac94ba142539b683c38138"]
def masterEquivariantQuantumDModule
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
    (degree : Fin (L + 1) → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint (masterEquivariantTarget X I).over) ℂ)).toRingHom
    ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H) (_unit : φ 0 = 1)
      (_homogeneous : ∀ j k, k ≠ degree j → (φ j) k = 0),
    Σ M₀ : ModuleCat ℂ, ({a : ℕ // 0 < a} → M₀ →ₗ[ℂ] M₀) × (M₀ →ₗ[ℂ] M₀) ×
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint (masterEquivariantTarget X I).over) 2 →
        M₀ →ₗ[ℂ] M₀) ×
      (M₀ → M₀ → ↥(effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) →
        ({a : ℕ // 0 < a} →₀ ℕ) → BorelLoopCohomologyRing PUnit.{1} ℂ) :=
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  fun φ _ homogeneous => equivariantQuantumDModule (masterEquivariantTarget X I)
    (masterTarget_action_coordinates g) ω degree φ ⟨φ, rfl⟩ homogeneous

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.unit_pullback_compat
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Restriction to a one-parameter subgroup commutes with pullback along an equivariant map. -/
@[blueprint "HodgeAtoms.torusBorelOneParameterRestriction_pullback"]
theorem torusBorelOneParameterRestriction_pullback (a b : ℤ) (Y Z : Type)
    [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y]
    [TopologicalSpace Z] [MulAction (Bool → ℂˣ) Z] [ContinuousSMul (Bool → ℂˣ) Z]
    (f : C(Y, Z)) (hf : ∀ (t : Bool → ℂˣ) y, f (t • y) = t • f y)
    (x : torusBorelCohomology Bool Z) :
    letI := loopCocharacterAction a b Y
    letI := loopCocharacterAction_continuousSMul a b Y
    letI := loopCocharacterAction a b Z
    letI := loopCocharacterAction_continuousSMul a b Z
    borelCohomologyRingPullback f (fun t y => hf (loopCocharacter a b t) y)
        (torusBorelOneParameterRestriction a b Z x) =
      torusBorelOneParameterRestriction a b Y
        (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf x) := by
  classical
  letI := loopCocharacterAction a b Y
  letI := loopCocharacterAction_continuousSMul a b Y
  letI := loopCocharacterAction a b Z
  letI := loopCocharacterAction_continuousSMul a b Z
  letI := unitTorusAction Y
  letI := unitTorusAction Z
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI : ContinuousSMul (Unit → ℂˣ) Z :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  apply (unitTorusBorelComparison_existsUnique Y).choose.injective
  rw [torusBorelOneParameterRestriction_apply a b Z x,
    torusBorelOneParameterRestriction_apply a b Y _]
  rw [unitTorusBorelComparison_borelCohomologyRingPullback f
    (fun t y => hf (loopCocharacter a b t) y)]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  have hφ : ∀ (t : Unit → ℂˣ) (y : Y),
      f (t • y) = ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) t • f y :=
    fun t y => hf (loopCocharacter a b (t ())) y
  have hcompL := torusBorelPullback_comp (MonoidHom.id (Unit → ℂˣ)) continuous_id
    ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
    ((loopCocharacter_continuous a b).comp (continuous_apply ()))
    f (fun t y => hf (loopCocharacter a b (t ())) y) (ContinuousMap.id Z) (fun _ _ => rfl) hφ
  have hcompR := torusBorelPullback_comp
    ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
    ((loopCocharacter_continuous a b).comp (continuous_apply ()))
    (MonoidHom.id (Bool → ℂˣ)) continuous_id
    (ContinuousMap.id Y) (fun _ _ => rfl) f hf hφ
  simp only [← AlgHom.comp_apply]
  rw [← hcompL, ← hcompR]
  simp

end HodgeAtoms

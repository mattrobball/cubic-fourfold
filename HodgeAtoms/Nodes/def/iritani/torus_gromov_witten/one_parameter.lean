module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.Algebra.Field.ULift
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- The algebraic one-parameter subgroup `s ↦ (s^a, s^b)` of the rank-two torus with coordinates
indexed by `true` and `false`. -/
@[no_expose] def loopTorusCocharacter (a b : ℤ) : G ⟶ T₂ :=
  TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
    TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
      (AddMonoidHom.toMultiplicative
        (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))

/-- The one-parameter subgroup `s ↦ (s^a, s^b)` on complex points. -/
def loopCocharacter (a b : ℤ) : ℂˣ →* (Bool → ℂˣ) :=
  MonoidHom.pi fun i => if i then zpowGroupHom a else zpowGroupHom b

/-- The one-parameter subgroup `s ↦ (s^a, s^b)` is continuous. -/
theorem loopCocharacter_continuous (a b : ℤ) : Continuous (loopCocharacter a b) :=
  continuous_pi fun i => by
    cases i
    · exact continuous_zpow b
    · exact continuous_zpow a

section

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The algebraic and analytic actions of the rank-one torus agree on complex points. -/
def IsRankOneTorusAction (Y : SmoothProjectiveComplexVariety) [ModObj (G).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] : Prop :=
  letI : MulAction (𝟙_ (Over S) ⟶ (G).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  ∀ (g : 𝟙_ (Over S) ⟶ (G).X) (x : ComplexPoint Y.over),
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x

end

section

variable (a b : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]

/-- The action of `ℂˣ` through the one-parameter subgroup `s ↦ (s^a, s^b)`. -/
abbrev loopCocharacterAction (a b : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction (Bool → ℂˣ) Y] : MulAction ℂˣ Y :=
  MulAction.compHom Y (loopCocharacter a b)

/-- The action through a one-parameter subgroup is continuous. -/
theorem loopCocharacterAction_continuousSMul [ContinuousSMul (Bool → ℂˣ) Y] :
    letI := loopCocharacterAction a b Y
    ContinuousSMul ℂˣ Y :=
  letI := loopCocharacterAction a b Y
  ⟨((loopCocharacter_continuous a b).comp continuous_fst).smul continuous_snd⟩

/-- Restriction of torus-equivariant classes along the one-parameter subgroup `s ↦ (s^a, s^b)`. -/
@[blueprint "torus_borel_one_parameter_restriction", no_expose]
def torusBorelOneParameterRestriction [ContinuousSMul (Bool → ℂˣ) Y] :
    letI := loopCocharacterAction a b Y
    letI := loopCocharacterAction_continuousSMul a b Y
    torusBorelCohomology Bool Y →ₐ[ℂ] BorelCohomologyRing Y ℂ :=
  letI := loopCocharacterAction a b Y
  letI := loopCocharacterAction_continuousSMul a b Y
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  ((unitTorusBorelComparison_existsUnique Y).choose.symm.toAlgHom).comp
    (torusBorelPullback (ι := Unit) (κ := Bool) (Y := Y) (Z := Y)
      ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id Y)
      (fun _ _ => rfl))

end

end HodgeAtoms

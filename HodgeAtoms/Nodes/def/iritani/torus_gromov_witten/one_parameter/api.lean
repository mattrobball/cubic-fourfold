module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter

public section

open CategoryTheory

namespace HodgeAtoms

/-- The value of `torusBorelOneParameterRestriction` on a class is the pullback of the class
along the included one-parameter subgroup, transported back by the unit-torus comparison. -/
theorem torusBorelOneParameterRestriction_apply (a b : ℤ) (Y : Type)
    [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y]
    (x : torusBorelCohomology Bool Y) :
    letI := loopCocharacterAction a b Y
    letI := loopCocharacterAction_continuousSMul a b Y
    letI := unitTorusAction Y
    letI : ContinuousSMul (Unit → ℂˣ) Y :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    torusBorelOneParameterRestriction a b Y x =
      (unitTorusBorelComparison_existsUnique Y).choose.symm.toAlgHom
        (torusBorelPullback
          ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id Y)
          (fun _ _ => rfl) x) :=
  by rfl

/-- Unfolding equation for the algebraic one-parameter subgroup `loopTorusCocharacter a b`. -/
theorem loopTorusCocharacter_eq (a b : ℤ) :
    loopTorusCocharacter a b =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
          (AddMonoidHom.toMultiplicative
            (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
              b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))) := by
  rfl

end HodgeAtoms

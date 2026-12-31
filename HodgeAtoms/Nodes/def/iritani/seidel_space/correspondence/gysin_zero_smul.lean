module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp

public section

namespace HodgeAtoms

/-- The Gysin map at zero commutes with multiplication by equivariant parameters. -/
theorem seidelGysinZero_smul (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (f : MvPolynomial Bool ℂ)
    (a : SeidelFibreCohomology 0 Y) :
    letI := seidelFibreAction 0 Y
    letI := seidelFibreAction_continuousSMul 0 Y
    letI := seidelSpaceAction_continuousSMul k Y
    seidelGysinZero k Y ((torusBorelParameterHom Bool Y f).val * a) =
      (torusBorelParameterHom Bool (SeidelSpace k Y) f).val * seidelGysinZero k Y a := by
  let := seidelFibreAction 0 Y
  let := seidelFibreAction_continuousSMul 0 Y
  let := seidelSpaceAction_continuousSMul k Y
  let P := (Subalgebra.center ℂ (torusBorelCohomology Bool (SeidelSpace k Y))).val.comp
    (torusBorelParameterHom Bool (SeidelSpace k Y))
  let Q := (Subalgebra.center ℂ (torusBorelCohomology Bool Y)).val.comp
    (torusBorelParameterHom Bool Y)
  have hp : (seidelRestrictZero k Y).comp P = Q := by
    apply MvPolynomial.algHom_ext
    intro i
    change seidelRestrictZero k Y
      (torusBorelParameterHom Bool (SeidelSpace k Y) (MvPolynomial.X i)).val =
        (torusBorelParameterHom Bool Y (MvPolynomial.X i)).val
    rw [torusBorelParameterHom_X, torusBorelParameterHom_X, seidelRestrictZero_eq]
    exact torusBorelPullback_characterClass (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y)
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
  have hpf : seidelRestrictZero k Y (P f) = Q f := DFunLike.congr_fun hp f
  have hc : seidelFibreLoopParameter 0 Y * Q f = Q f * seidelFibreLoopParameter 0 Y :=
    Subalgebra.mem_center_iff.mp (torusBorelParameterHom Bool Y f).property _
  change seidelGysinZero k Y (Q f * a) = P f * seidelGysinZero k Y a
  apply sub_eq_zero.mp
  apply (seidelRestrictionPair_existsUnique k Y 0 0).unique
  · constructor
    · rw [map_sub, map_mul (seidelRestrictZero k Y), seidelGysinZero_restrictZero,
        seidelGysinZero_restrictZero, hpf, ← mul_assoc, hc, mul_assoc, sub_self]
    · rw [map_sub, map_mul (seidelRestrictInfinity k Y), seidelGysinZero_restrictInfinity,
        seidelGysinZero_restrictInfinity, mul_zero, sub_self, mul_zero, zero_add, map_zero]
  · rw [map_zero, map_zero, mul_zero, zero_add, map_zero]
    exact ⟨rfl, rfl⟩

end HodgeAtoms

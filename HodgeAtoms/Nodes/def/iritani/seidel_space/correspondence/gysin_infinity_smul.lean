module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp

public section

namespace HodgeAtoms

/-- The Gysin map at infinity commutes with multiplication by equivariant parameters. -/
theorem seidelGysinInfinity_smul (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (f : MvPolynomial Bool ℂ)
    (a : SeidelFibreCohomology k Y) :
    letI := seidelFibreAction k Y
    letI := seidelFibreAction_continuousSMul k Y
    letI := seidelSpaceAction_continuousSMul k Y
    seidelGysinInfinity k Y ((torusBorelParameterHom Bool Y f).val * a) =
      (torusBorelParameterHom Bool (SeidelSpace k Y) f).val * seidelGysinInfinity k Y a := by
  let := seidelFibreAction k Y
  let := seidelFibreAction_continuousSMul k Y
  let := seidelSpaceAction_continuousSMul k Y
  let P := (Subalgebra.center ℂ (torusBorelCohomology Bool (SeidelSpace k Y))).val.comp
    (torusBorelParameterHom Bool (SeidelSpace k Y))
  let Q := (Subalgebra.center ℂ (torusBorelCohomology Bool Y)).val.comp
    (torusBorelParameterHom Bool Y)
  have hp : (seidelRestrictInfinity k Y).comp P = Q := by
    apply MvPolynomial.algHom_ext
    intro i
    change seidelRestrictInfinity k Y
      (torusBorelParameterHom Bool (SeidelSpace k Y) (MvPolynomial.X i)).val =
        (torusBorelParameterHom Bool Y (MvPolynomial.X i)).val
    rw [torusBorelParameterHom_X, torusBorelParameterHom_X, seidelRestrictInfinity_eq]
    exact torusBorelPullback_characterClass (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y)
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
  have hpf : seidelRestrictInfinity k Y (P f) = Q f := DFunLike.congr_fun hp f
  have hc : seidelFibreLoopParameter k Y * Q f = Q f * seidelFibreLoopParameter k Y :=
    Subalgebra.mem_center_iff.mp (torusBorelParameterHom Bool Y f).property _
  change seidelGysinInfinity k Y (Q f * a) = P f * seidelGysinInfinity k Y a
  apply sub_eq_zero.mp
  apply (seidelRestrictionPair_existsUnique k Y 0 0).unique
  · constructor
    · rw [map_sub, map_mul (seidelRestrictZero k Y), seidelGysinInfinity_restrictZero,
        seidelGysinInfinity_restrictZero, mul_zero, sub_self]
    · have hsign : Q f * -(seidelFibreLoopParameter k Y * a) =
          -(seidelFibreLoopParameter k Y * (Q f * a)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← mul_assoc (seidelFibreLoopParameter k Y) (Q f) a, hc, mul_assoc,
          ← mul_add, neg_add_cancel, mul_zero]
      rw [map_sub, map_mul (seidelRestrictInfinity k Y),
        seidelGysinInfinity_restrictInfinity, seidelGysinInfinity_restrictInfinity,
        hpf, hsign, sub_self, mul_zero, zero_add, map_zero]
  · rw [map_zero, map_zero, mul_zero, zero_add, map_zero]
    exact ⟨rfl, rfl⟩

end HodgeAtoms

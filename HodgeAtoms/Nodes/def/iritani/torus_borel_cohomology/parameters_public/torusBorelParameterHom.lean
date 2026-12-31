module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass_central
public import Mathlib.RingTheory.MvPolynomial

public noncomputable section

open CategoryTheory

namespace HodgeAtoms




section

variable {ι Y Z : Type} [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [ContinuousSMul (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]


end



/-- The structure map of torus-equivariant Borel cohomology over the polynomial ring in the
equivariant parameters of the coordinate characters, into the center. -/
def torusBorelParameterHom (ι Y : Type) [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y] :
    MvPolynomial ι ℂ →ₐ[ℂ] Subalgebra.center ℂ (torusBorelCohomology ι Y) :=
  MvPolynomial.aeval fun i =>
    ⟨torusBorelCharacterClass ι Y (Pi.evalMonoidHom (fun _ : ι => ℂˣ) i) (continuous_apply i),
      Subalgebra.mem_center_iff.mpr (torusBorelCharacterClass_central ι Y _ _)⟩

/-- The parameter homomorphism sends the `i`-th variable to the `i`-th character
class, as an element of the center. -/
theorem torusBorelParameterHom_X (ι Y : Type) [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y] (i : ι) :
    torusBorelParameterHom ι Y (MvPolynomial.X i) =
      ⟨torusBorelCharacterClass ι Y (Pi.evalMonoidHom (fun _ : ι => ℂˣ) i)
          (continuous_apply i),
        Subalgebra.mem_center_iff.mpr (torusBorelCharacterClass_central ι Y _ _)⟩ := by
  simp only [torusBorelParameterHom, MvPolynomial.aeval_X]

end HodgeAtoms

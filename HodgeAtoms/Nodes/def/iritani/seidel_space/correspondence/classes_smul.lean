module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- The identification of the Seidel variety with the topological model respects
multiplication by the two equivariant parameters. -/
theorem SeidelVariety.classes_smul {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (f : MvPolynomial Bool ℂ)
    (x : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))) :
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
    E.classes ((torusBorelParameterHom Bool (SeidelSpace k (ComplexPoint Y.over)) f).val * x) =
      (torusBorelParameterHom Bool (ComplexPoint E.variety.over) f).val * E.classes x := by
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  let := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  let P := (Subalgebra.center ℂ
    (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))).val.comp
    (torusBorelParameterHom Bool (SeidelSpace k (ComplexPoint Y.over)))
  let Q := (Subalgebra.center ℂ (torusBorelCohomology Bool (ComplexPoint E.variety.over))).val.comp
    (torusBorelParameterHom Bool (ComplexPoint E.variety.over))
  have hp : E.classes.comp P = Q := by
    apply MvPolynomial.algHom_ext
    intro i
    change E.classes
        (torusBorelParameterHom Bool (SeidelSpace k (ComplexPoint Y.over)) (MvPolynomial.X i)).val =
      (torusBorelParameterHom Bool (ComplexPoint E.variety.over) (MvPolynomial.X i)).val
    rw [torusBorelParameterHom_X, torusBorelParameterHom_X, E.classes_apply]
    exact torusBorelPullback_characterClass (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points.symm, E.points.symm.continuous⟩
      (fun t y => E.points.symm_apply_apply (t • E.points.symm y))
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
  have hf : E.classes (P f) = Q f := DFunLike.congr_fun hp f
  change E.classes (P f * x) = Q f * E.classes x
  rw [map_mul, hf]

end HodgeAtoms

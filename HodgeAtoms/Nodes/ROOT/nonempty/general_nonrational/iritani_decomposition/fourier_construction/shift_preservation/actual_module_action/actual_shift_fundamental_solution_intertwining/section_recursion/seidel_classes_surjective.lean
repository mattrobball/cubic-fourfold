module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

section FibreVariety

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The class map of a Seidel variety is surjective: the inverse is pullback along
the identification of its complex points with the Seidel space. -/
theorem seidelClasses_surjective {k : ℤ} (E : SeidelVariety k Y) :
    letI := E.pointsAction
    Function.Surjective (E.classes) := by
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  let inv : torusBorelCohomology Bool (ComplexPoint E.variety.over) →ₐ[ℂ]
      torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)) :=
    torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points, E.points.continuous⟩ (fun t y => by
        show E.points (t • y) = E.points (t • E.points.symm (E.points y))
        rw [E.points.symm_apply_apply])
  have hcomp : E.classes.comp inv = AlgHom.id ℂ _ := by
    have hcls : E.classes = torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
        ⟨E.points.symm, E.points.symm.continuous⟩
        (fun t x => E.points.symm_apply_apply (t • E.points.symm x)) :=
      AlgHom.ext fun x => SeidelVariety.classes_apply E x
    have hcomp' := (torusBorelPullback_comp (φ₁ := MonoidHom.id (Bool → ℂˣ))
      (φ₂ := MonoidHom.id (Bool → ℂˣ))
      (hφ₁ := continuous_id) (hφ₂ := continuous_id)
      (f₁ := (⟨E.points.symm, E.points.symm.continuous⟩ : C(ComplexPoint E.variety.over,
        SeidelSpace k (ComplexPoint Y.over))))
      (f₂ := (⟨E.points, E.points.continuous⟩ : C(SeidelSpace k (ComplexPoint Y.over),
        ComplexPoint E.variety.over)))
      (hf₁ := fun t x => E.points.symm_apply_apply (t • E.points.symm x))
      (hf₂ := fun t y => by
        show E.points (t • y) = E.points (t • E.points.symm (E.points y))
        rw [E.points.symm_apply_apply])
      (hf := fun t y => by
        show E.points (E.points.symm (E.points (t • E.points.symm y))) =
          E.points (t • E.points.symm (E.points (E.points.symm y)))
        simp only [E.points.symm_apply_apply, E.points.apply_symm_apply])).symm
    rw [hcls]
    refine hcomp'.trans ?_
    have hf2 : (⟨E.points, E.points.continuous⟩ : C(SeidelSpace k (ComplexPoint Y.over),
          ComplexPoint E.variety.over)).comp
        ⟨E.points.symm, E.points.symm.continuous⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => E.points.apply_symm_apply x
    simp only [MonoidHom.comp_id, hf2]
    exact torusBorelPullback_id
  intro z
  exact ⟨inv z, by
    have h := AlgHom.congr_fun hcomp z
    simpa using h⟩

end FibreVariety

end HodgeAtoms

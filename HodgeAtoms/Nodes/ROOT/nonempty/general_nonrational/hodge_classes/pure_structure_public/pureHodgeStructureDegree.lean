module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.existsPureHodgeStructureDegree

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct ContDiff Manifold

namespace HodgeAtoms



/-- The pure rational Hodge structure of weight `2 * p` on the degree-`2 * p` rational Betti
cohomology of `Y`, uniquely determined by the geometric Hodge components under coefficient
comparison. -/
@[irreducible]
noncomputable def pureHodgeStructureDegree (Y : SmoothProjectiveComplexVariety) (p : ℕ) :
    HodgeStructure.Pure
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * p)).obj (Opposite.op (TopCat.of Y.analyticPoint)))
      (2 * p) :=
  (existsPureHodgeStructureDegree Y p).choose

/-- The `(p,p)` piece of the chosen pure Hodge structure `pureHodgeStructureDegree Y p`
corresponds to the geometric Hodge component under rational-to-complex coefficient
comparison. -/
theorem pureHodgeStructureDegree_piece
    (Y : SmoothProjectiveComplexVariety) (p : ℕ) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HQ : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let HC : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    let component : ∀ r s : ℕ, Submodule ℂ (HC (r + s)) :=
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    let diagonal : Submodule ℂ (HC (2 * p)) := (two_mul p).symm ▸ component p p
    let j : HQ (2 * p) →ₗ[ℚ] HC (2 * p) := (complexCoefficients Y.analyticPoint (2 * p)).1.1
    (pureHodgeStructureDegree Y p).piece p p = diagonal.comap (j.liftBaseChange ℂ) := by
  rw [pureHodgeStructureDegree]
  simpa only [dite_eq_left (two_mul p).symm] using
    (existsPureHodgeStructureDegree Y p).choose_spec.1 p p

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An isomorphism of derived pullbacks induces an isomorphism on each cohomology sheaf. -/
theorem IsInducedCohomologyLinearization.isIso
    {P X : StackInGroupoids.{u}}
    {p a : StackInGroupoids.Hom P X} {hX : IsDeligneMumford X} {hP : IsDeligneMumford P}
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K}
    {n : ℤ}
    {l : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K)}
    (hl : IsInducedCohomologyLinearization p a hX hP K α n l) (hα : IsIso α) : IsIso l := by
  obtain ⟨ep, ea, _, _, h⟩ := hl
  have h₁ : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules P) n).map α) :=
    Functor.map_isIso _ α
  have h₂ : IsIso (l ≫ ea.hom.app K) := by
    rw [h]
    exact IsIso.comp_isIso' (ep.app K).isIso_hom h₁
  have h₃ : IsIso (ea.hom.app K) := (ea.app K).isIso_hom
  exact IsIso.of_isIso_comp_right l (ea.hom.app K)

end HodgeAtoms.Stack

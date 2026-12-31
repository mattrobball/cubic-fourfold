module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.single_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.single_square

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- Pass the restricted obstruction square to the ordinary differential module. -/
theorem IsInducedCohomologyLinearization.degreeZero_square
    {P X : StackInGroupoids.{u}} {p a : StackInGroupoids.Hom P X}
    {hX : IsDeligneMumford X} {hP : IsDeligneMumford P}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K}
    {l : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ 0).obj K) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ 0).obj K)}
    (hl : IsInducedCohomologyLinearization p a hX hP K α 0 l)
    {M : DifferentialStackModules X} (f : K ⟶ dmDegreeZero M)
    (β : (dmModulePullback p hX hP).obj M ⟶ (dmModulePullback a hX hP).obj M)
    (hs : (dmStackDerivedPullback p hX hP).map f ≫ dmDegreeZeroPullback p hX hP M ≫
        (DerivedCategory.singleFunctor _ 0).map β =
      α ≫ (dmStackDerivedPullback a hX hP).map f ≫ dmDegreeZeroPullback a hX hP M) :
    let e := (DerivedCategory.homologyFunctor _ 0).map f ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app M
    (dmModulePullback p hX hP).map e ≫ β = l ≫ (dmModulePullback a hX hP).map e := by
  obtain ⟨ep, ea, hp, ha, h⟩ := hl
  exact homology_single_square (dmModulePullback p hX hP) (dmModulePullback a hX hP)
    (dmStackDerivedPullback p hX hP) (dmStackDerivedPullback a hX hP) K M f α β ep ea l
    (dmDegreeZeroPullback p hX hP M) (dmDegreeZeroPullback a hX hP M) h
    (IsDerivedPullbackHomologyComparison.single_zero (inducedEtaleRingedToposMorphism p hX hP) ep hp M)
    (IsDerivedPullbackHomologyComparison.single_zero (inducedEtaleRingedToposMorphism a hX hP) ea ha M)
    hs

end HodgeAtoms.Stack

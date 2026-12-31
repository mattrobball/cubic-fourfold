module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.comparison_unique

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A square between two derived descent maps gives a square on cohomology,
even if the induced linearizations use separately chosen comparisons. -/
theorem IsInducedCohomologyLinearization.naturality
    {P X : StackInGroupoids.{u}}
    {p a : StackInGroupoids.Hom P X} {hX : IsDeligneMumford X} {hP : IsDeligneMumford P}
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    {K L : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K}
    {β : (dmStackDerivedPullback p hX hP).obj L ⟶ (dmStackDerivedPullback a hX hP).obj L}
    {n : ℤ}
    {l : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K)}
    {m : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj L) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj L)}
    (hl : IsInducedCohomologyLinearization p a hX hP K α n l)
    (hm : IsInducedCohomologyLinearization p a hX hP L β n m)
    (f : K ⟶ L)
    (hf : (dmStackDerivedPullback p hX hP).map f ≫ β =
      α ≫ (dmStackDerivedPullback a hX hP).map f) :
    (dmModulePullback p hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) ≫ m =
      l ≫ (dmModulePullback a hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) := by
  obtain ⟨ep, ea, hp, ha, hK⟩ := hl
  obtain ⟨ep', ea', hp', ha', hL⟩ := hm
  have h₁ : ep = ep' := by
    have he := @isDerivedPullbackHomologyComparison_unique.{u + 1}
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp'
    simpa only [eq_mp_eq_cast, cast_inj] using he
  have h₂ : ea = ea' := by
    have he := @isDerivedPullbackHomologyComparison_unique.{u + 1}
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha ha'
    simpa only [eq_mp_eq_cast, cast_inj] using he
  subst ep'
  subst ea'
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
  have hs : H.map ((dmStackDerivedPullback p hX hP).map f) ≫ H.map β =
      H.map α ≫ H.map ((dmStackDerivedPullback a hX hP).map f) := by
    rw [← Functor.map_comp, hf, Functor.map_comp]
  have hpF : (dmModulePullback p hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) ≫
      ep.hom.app L = ep.hom.app K ≫ H.map ((dmStackDerivedPullback p hX hP).map f) :=
    ep.hom.naturality f
  have haF : (dmModulePullback a hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) ≫
      ea.hom.app L = ea.hom.app K ≫ H.map ((dmStackDerivedPullback a hX hP).map f) :=
    ea.hom.naturality f
  rw [← cancel_mono (ea.hom.app L), Category.assoc, hL, ← Category.assoc, hpF,
    Category.assoc, hs, Category.assoc l, haF, ← Category.assoc l, hK, Category.assoc]

end HodgeAtoms.Stack

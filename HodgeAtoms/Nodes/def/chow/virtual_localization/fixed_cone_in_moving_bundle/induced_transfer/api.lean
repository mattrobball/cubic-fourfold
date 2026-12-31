module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.induced_linearization.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Comparisons inducing the target linearization also induce a source map
on cohomology for which a derived equivariant arrow remains equivariant. -/
theorem IsInducedCohomologyLinearization.exists_source
    {P X : StackInGroupoids.{u}}
    {p a : StackInGroupoids.Hom P X} {hX : IsDeligneMumford X} {hP : IsDeligneMumford P}
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    {K L : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {α : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback a hX hP).obj K}
    {β : (dmStackDerivedPullback p hX hP).obj L ⟶ (dmStackDerivedPullback a hX hP).obj L}
    {n : ℤ}
    {m : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj L) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj L)}
    (hm : IsInducedCohomologyLinearization p a hX hP L β n m)
    (f : K ⟶ L)
    (hf : (dmStackDerivedPullback p hX hP).map f ≫ β =
      α ≫ (dmStackDerivedPullback a hX hP).map f) :
    ∃ l : (dmModulePullback p hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K) ⟶
        (dmModulePullback a hX hP).obj ((DerivedCategory.homologyFunctor _ n).obj K),
      IsInducedCohomologyLinearization p a hX hP K α n l ∧
      (dmModulePullback p hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) ≫ m =
        l ≫ (dmModulePullback a hX hP).map ((DerivedCategory.homologyFunctor _ n).map f) := by
  have hm₀ := hm
  obtain ⟨ep, ea, hp, ha, _⟩ := hm
  let J := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
  let l := ep.hom.app K ≫ J.map α ≫ ea.inv.app K
  have hl : IsInducedCohomologyLinearization p a hX hP K α n l := by
    refine ⟨ep, ea, hp, ha, ?_⟩
    unfold l
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg (fun z => ep.hom.app K ≫ z) (Category.comp_id (J.map α))
  exact ⟨l, hl, hl.naturality hm₀ f hf⟩

end HodgeAtoms.Stack

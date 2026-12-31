module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.KeelMoriTheorem
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.ModuliSpaceBasics

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u w

/-- Comparison of an existing categorical moduli map with a uniform one: on a big
fppf site, an algebraic stack with finite inertia and an existing categorical moduli
map admits a uniform categorical moduli map whose target is isomorphic to the
existing target, compatibly with the two maps. This is the shared bridge for
`coarseRestrict_comparisonIso_sigmaExists`: the uniform target is then transported
along the isomorphism, and uniformity is applied to its flat base changes. -/
@[blueprint "uniform_categorical_comparison"]
theorem exists_uniformCategoricalComparison_of_isFinite_inertia
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
    (hI : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFinite B S hS
      (Stacks.AlgebraicGeometry.Stack.inertiaProjectionAlgebraicStacks B S hS 𝒳))
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    {f : 𝒳 ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS Y.obj Y.property}
    (hf : Stacks.AlgebraicGeometry.Stack.IsCategoricalModuliSpace B S hS Y f.hom) :
    ∃ (Y₀ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
      (f₀ : 𝒳 ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS Y₀.obj Y₀.property),
      Stacks.AlgebraicGeometry.Stack.IsUniformCategoricalModuliSpace B S hS Y₀ f₀.hom ∧
      ∃ e : Y ≅ Y₀,
        f.hom ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val = f₀.hom := by
  obtain ⟨Y₀, f₀, hunif, -, -, -⟩ :=
    Stacks.AlgebraicGeometry.Stack.exists_isUniformCategoricalModuliSpace_of_isFinite_inertia
      B S hS 𝒳 hI
  have hcat₀ := Stacks.AlgebraicGeometry.Stack.isCategoricalModuliSpace_of_isUniformCategoricalModuliSpace
    B S hS hunif
  obtain ⟨e, he⟩ := Stacks.AlgebraicGeometry.Stack.exists_iso_of_isCategoricalModuliSpace
    B S hS hf hcat₀
  exact ⟨Y₀, f₀, hunif, e, he⟩

end HodgeAtoms.Stack

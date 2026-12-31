module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack

/-!
# Integral closed substacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`IntegralClosedSubstack` (stated there over `Spec ℂ`; nothing in it uses the complex numbers),
with the closed substack as a stack in groupoids.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u


namespace IntegralSubstack

/-- An integral closed substack of a stack `X` over `B` that is Deligne–Mumford, separated and of
finite type over `B`: a closed substack `W` of `X` whose point space `|W|` is irreducible, which has
an étale surjective scheme atlas, all of whose étale surjective scheme atlases are reduced, with a
dimension equal to the Krull dimension of every such atlas. -/
@[blueprint "def.stack_layer.users.dm_stacks.integral_closed_substack"]
structure IntegralClosedSubstack {B : Scheme.{u}} (X : StackOver B) where
  isSeparated : dmFiniteTypeProperStacks.IsSeparatedStack X
  isFiniteType : dmFiniteTypeProperStacks.IsFiniteTypeStack X
  isDeligneMumford : IsDeligneMumford X.X
  /-- The closed substack. -/
  W : ClosedSubstack X.X
  irreducible :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.toStack
    IrreducibleSpace (dmFiniteTypeProperStacks.points W.toStack)
  etaleAtlas_exists : ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
    IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p
  etaleAtlases_reduced : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
    IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
        IsReduced U
  /-- The dimension of `W`. -/
  dimension : WithBot ℕ∞
  dimension_eq_atlas : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
    IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
        topologicalKrullDim U = dimension

end IntegralSubstack

end HodgeAtoms.Stack

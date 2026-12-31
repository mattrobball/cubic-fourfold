module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

/-!
# The finite-type, Deligne--Mumford and proper stack definition bundle

Split out of `dm_realization/v1.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory


/-- The point-space and stack-property notions for the finite-type and proper-stack definitions:
field points, points and their topology, points of base changes over a base scheme, the
finite-type, Deligne–Mumford, separated, universally closed and proper notions, and
quasi-compactness and quasi-separatedness of morphisms. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.definition_bundle"]
structure StackDefinitionBundle where
  fieldPoint : SchPseudofunctor.{u} → Type (u + 1)
  points : StackInGroupoids.{u} → Type (u + 1)
  pointOfScheme : ∀ (X : StackInGroupoids.{u}) (T : Scheme.{u}),
    StackInGroupoids.Hom (schemeStack T) X → T → points X
  pointsTopology : ∀ X : StackInGroupoids.{u}, TopologicalSpace (points X)
  baseChangePoints : ∀ {B : Scheme.{u}}, StackOver B → Over B → Type (u + 1)
  baseChangePointOfScheme : ∀ {B : Scheme.{u}} (𝒳 : StackOver B) (T W : Over B),
    StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom))) 𝒳 →
      (W ⟶ T) → W.left → baseChangePoints 𝒳 T
  baseChangePointsTopology : ∀ {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B),
    TopologicalSpace (baseChangePoints 𝒳 T)
  baseChangePointsProjection : ∀ {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B),
    baseChangePoints 𝒳 T → Points (yoneda.obj T.left)
  IsLocallyOfFiniteTypeStack : ∀ {B : Scheme.{u}}, StackOver B → Prop
  IsFiniteTypeStack : ∀ {B : Scheme.{u}}, StackOver B → Prop
  IsDeligneMumfordStack : StackInGroupoids.{u} → Prop
  IsSeparatedStack : ∀ {B : Scheme.{u}}, StackOver B → Prop
  IsUniversallyClosedStack : ∀ {B : Scheme.{u}}, StackOver B → Prop
  IsProperStack : ∀ {B : Scheme.{u}}, StackOver B → Prop
  IsQuasiSeparatedHom : BaseHomProperty.{u}
  IsQuasiCompactStackHom : ∀ {F G : SchPseudofunctor.{u}}, (F ⟶ G) → Prop
  IsQuasiSeparatedStackHom : ∀ {F G : SchPseudofunctor.{u}}, (F ⟶ G) → Prop
  HasQuasiCompactAndQuasiSeparatedDiagonal : StackInGroupoids.{u} → Prop



end HodgeAtoms.Stack

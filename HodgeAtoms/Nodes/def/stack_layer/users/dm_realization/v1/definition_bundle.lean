module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str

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

/-- A field-valued point of the base change `𝒳 ×_B T` of a stack `𝒳` over `B` by a scheme `T`
over `B`: the spectrum of a field `S`, an object `x` of `𝒳` over `S` and a morphism `S ⟶ T`
whose composite with `T ⟶ B` is the structure map of `x`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.base_change_field_point"]
structure BaseChangedStackFieldPoint {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B) where
  /-- The scheme, the spectrum of a field. -/
  S : Scheme.{u}
  /-- `S` is the spectrum of a field. -/
  isSpecOfField : IsSpecOfField S
  /-- The object of `𝒳` over `S`. -/
  x : 𝒳.X.toSchPseudofunctor.obj ⟨op S⟩
  /-- The morphism to `T`. -/
  map : S ⟶ T.left
  /-- The two morphisms `S ⟶ B` agree. -/
  over : map ≫ T.hom = 𝒳.str x




end HodgeAtoms.Stack

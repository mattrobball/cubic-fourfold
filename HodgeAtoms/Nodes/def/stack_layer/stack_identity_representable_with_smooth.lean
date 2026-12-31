module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-! # The identity of a stack in groupoids is representable with smooth projections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The identity of a stack in groupoids `X` is representable by algebraic spaces with smooth
projections: the identity is a fibrewise equivalence, so it is representable with every property
that identities of schemes have, and the identity of a scheme is smooth on the identity étale
presentation of its functor of points. -/
@[blueprint "def.stack_layer.stack_identity_representable_with_smooth"]
theorem stackIdentity_isRepresentableWithSmooth (X : StackInGroupoids.{u}) :
    IsRepresentableWith (HoldsViaSome @Smooth) (𝟙 X.toSchPseudofunctor) := by
  refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 X)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id X) _ ?_
  intro T
  refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
  have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
    simp
  rw [hid]
  exact inferInstanceAs (Smooth (𝟙 T))

end HodgeAtoms.Stack

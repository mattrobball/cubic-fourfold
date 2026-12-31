module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts

/-! # The identity map of the stack of a scheme is representable with `HoldsViaSome P`

When `P` holds for identities of schemes, `HoldsViaSome P` holds for the identity map of
the stack of a scheme: the identity is a fibrewise equivalence, and fibrewise equivalences
are representable whenever the identity case of `P` is.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The identity map of the stack of a scheme is representable with `HoldsViaSome P` when
`P` holds for identities of schemes. -/
@[blueprint "expected_dimension_and_chow_degree.isRepresentableWith_strongTrans_id"]
theorem isRepresentableWith_strongTrans_id {U : Scheme.{u}} {P : MorphismProperty Scheme.{u}}
    (hP : ∀ W : Scheme.{u}, P (𝟙 W)) :
    IsRepresentableWith (HoldsViaSome P)
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) :=
  isRepresentableWith_of_fiberwiseEquiv_holdsViaSome hP _
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack U))

end HodgeAtoms.Stack

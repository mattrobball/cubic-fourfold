module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import all HodgeAtoms.Nodes.«def».stack_layer.representable_with

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Characterization of representability with a base-hom property by its groupoid and
representation data. -/
theorem isRepresentableWith_iff {P : BaseHomProperty.{u}} {F G : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) :
    IsRepresentableWith P f ↔
      IsGroupoidValued F ∧ IsGroupoidValued G ∧
        ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G),
          ∃ R : SpaceRep f t, P R.toBase := Iff.rfl

end HodgeAtoms.Stack

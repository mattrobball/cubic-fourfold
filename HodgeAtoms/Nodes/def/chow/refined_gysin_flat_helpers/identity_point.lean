module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# Modifications on the stack of a scheme

A modification between maps from the stack of a scheme is the same as an arrow at the point given
by the identity.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The point of the stack of a scheme given by a morphism. -/
abbrev homPoint {T U : Scheme.{u}} (g : T ⟶ U) : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ :=
  show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩

/-- Two modifications of maps from the stack of a scheme agree if they agree at the identity
point. -/
theorem modification_eq_of_app_identityPoint {U : Scheme.{u}} {Q : SchPseudofunctor.{u}}
    {p q : (schemeStack U).toSchPseudofunctor ⟶ Q} (η η' : p ⟶ q)
    (h : (η.as.app ⟨op U⟩).toNatTrans.app (homPoint (𝟙 U)) =
      (η'.as.app ⟨op U⟩).toNatTrans.app (homPoint (𝟙 U))) : η = η' :=
  (Pseudofunctor.yonedaEquiv.{u + 1} Q U).functor.map_injective h

/-- An arrow at the identity point extends to a modification. -/
theorem exists_modification_app_identityPoint {U : Scheme.{u}} {Q : SchPseudofunctor.{u}}
    {p q : (schemeStack U).toSchPseudofunctor ⟶ Q}
    (θ : (p.app ⟨op U⟩).toFunctor.obj (homPoint (𝟙 U)) ⟶
      (q.app ⟨op U⟩).toFunctor.obj (homPoint (𝟙 U))) :
    ∃ η : p ⟶ q, (η.as.app ⟨op U⟩).toNatTrans.app (homPoint (𝟙 U)) = θ :=
  ⟨(Pseudofunctor.yonedaEquiv.{u + 1} Q U).functor.preimage θ,
    (Pseudofunctor.yonedaEquiv.{u + 1} Q U).functor.map_preimage θ⟩

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

/-! # Constructing and projecting morphisms of stacks over a scheme -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StackOver.Hom

universe u

/-- The underlying strong transformation of a morphism over `S` commutes with the
structure morphisms to the stack represented by `S`. -/
theorem comm {S : Scheme.{u}} {X Y : StackOver S} (f : StackOver.Hom X Y) :
    (Over.Hom.left f).vcomp Y.toBase = X.toBase :=
  Over.w f

/-- The pointwise constructor retains its input strong transformation. -/
@[simp]
theorem toStrongTrans_mk' {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (f : StackInGroupoids.Hom 𝒳.X 𝒴.X)
    (h : ∀ (T : Scheme.{u}) (x : 𝒳.X.toSchPseudofunctor.obj (LocallyDiscrete.mk (op T))),
      𝒴.str ((f.app (LocallyDiscrete.mk (op T))).toFunctor.obj x) = 𝒳.str x) :
    Over.Hom.left (mk' f h) = f :=
  rfl

end HodgeAtoms.Stack.StackOver.Hom

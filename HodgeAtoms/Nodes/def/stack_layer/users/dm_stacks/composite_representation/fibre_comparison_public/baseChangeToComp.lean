module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Comparing the 2-fibre products of `f`, of `g` and of the composite `f ≫ g` -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w v₁ u₁

attribute [local instance] CategoryTheory.uliftCategory

section General

variable {D : Type u₁} [Category.{v₁} D]
  {A B C H : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v, w}}
  (f : A.StrongTrans B) (g : B.StrongTrans C) (t : H.StrongTrans C)



end General

variable {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
  {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)

variable {Z : Scheme.{u}}

/-- From an object `c₀ = (β, τ, e)` of `B ×_C h_T` over `Z`, the map
`A ×_B h_Z ⟶ A ×_C h_T` over `b`: `(a, s, φ) ↦ (a, s^*τ, g(φ) ≫ s^*e)`. -/
def baseChangeToComp
    (c₀ : CategoricalPullback (g.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor)
    {b : Scheme.{u}ᵒᵖ}
    (d : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor) :
    CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  let s : op Z ⟶ b := (pt (yoneda.obj Z) (T := b.unop) d.snd).op
  let cs := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t s).obj c₀
  ⟨d.fst, cs.snd, (g.app ⟨b⟩).toFunctor.mapIso d.iso ≪≫ cs.iso⟩



end HodgeAtoms.Stack

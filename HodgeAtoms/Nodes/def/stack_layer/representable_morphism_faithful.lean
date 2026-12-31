module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # Representable morphisms of stacks are faithful on fibres -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- A representable morphism of stacks by algebraic spaces is faithful on every
fibre. -/
@[blueprint "representable_morphism_faithful_on_fibres"]
theorem faithful_of_representable {X Y : StackInGroupoids.{u}}
    {P : BaseHomProperty.{u}} {j : StackInGroupoids.Hom X Y} (hj : IsRepresentableWith P j)
    {V : Scheme.{u}} {x x' : X.toSchPseudofunctor.obj ⟨op V⟩} (μ μ' : x ⟶ x')
    (h : (j.app ⟨op V⟩).toFunctor.map μ = (j.app ⟨op V⟩).toFunctor.map μ') : μ = μ' := by
  have := Y.isGroupoid
  let E := Pseudofunctor.yonedaEquiv.{u + 1} Y.toSchPseudofunctor V
  let y := E.inverse.obj ((j.app ⟨op V⟩).toFunctor.obj x')
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff _).1 hj).2.2 V y
  let i : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm (𝟙 V)
  have thin : ∀ c d : CategoricalPullback (j.app ⟨op V⟩).toFunctor
      (Pseudofunctor.StrongTrans.app y ⟨op V⟩).toFunctor, Subsingleton (c ⟶ d) := fun c d => by
    have := R.isEquivalence (op V)
    have : ∀ a b : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op V⟩, Subsingleton (a ⟶ b) :=
      fun a b => (Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} R.space ⟨op V⟩).subsingleton a b
    exact ((Functor.FullyFaithful.ofFullyFaithful (R.equiv (op V)).inv).homEquiv).subsingleton
  let ε : (Pseudofunctor.StrongTrans.app y ⟨op V⟩).toFunctor.obj i ≅
      (j.app ⟨op V⟩).toFunctor.obj x' := E.counitIso.app ((j.app ⟨op V⟩).toFunctor.obj x')
  let c : CategoricalPullback (j.app ⟨op V⟩).toFunctor
      (Pseudofunctor.StrongTrans.app y ⟨op V⟩).toFunctor :=
    ⟨x, i, asIso ((j.app ⟨op V⟩).toFunctor.map μ) ≪≫ ε.symm⟩
  let d : CategoricalPullback (j.app ⟨op V⟩).toFunctor
      (Pseudofunctor.StrongTrans.app y ⟨op V⟩).toFunctor := ⟨x', i, ε.symm⟩
  let m : c ⟶ d := { fst := μ, snd := 𝟙 i, w := by simp [c, d] }
  let m' : c ⟶ d := { fst := μ', snd := 𝟙 i, w := by simp [c, d, h] }
  exact congrArg CategoricalPullback.Hom.fst ((thin c d).elim m m')

end HodgeAtoms.Stack

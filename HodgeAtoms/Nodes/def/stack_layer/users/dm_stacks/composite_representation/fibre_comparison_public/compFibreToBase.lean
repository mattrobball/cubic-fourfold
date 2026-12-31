module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Category.Quiv
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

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

/-- The functor `A ×_C H ⟶ B ×_C H` induced by `f` on the fibres over `b`. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.fibre_comparison"]
def compFibreToBase (b : Dᵒᵖ) :
    CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor where
  obj c := ⟨(f.app ⟨b⟩).toFunctor.obj c.fst, c.snd, c.iso⟩
  map k := ⟨(f.app ⟨b⟩).toFunctor.map k.fst, k.snd, k.w⟩
  map_id c := by
    apply CategoricalPullback.hom_ext
    · exact (f.app ⟨b⟩).toFunctor.map_id _
    · rfl
  map_comp k l := by
    apply CategoricalPullback.hom_ext
    · exact (f.app ⟨b⟩).toFunctor.map_comp _ _
    · rfl


end General






end HodgeAtoms.Stack

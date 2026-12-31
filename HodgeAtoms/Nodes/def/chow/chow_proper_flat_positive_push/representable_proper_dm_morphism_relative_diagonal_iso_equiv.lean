module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The relative diagonal has compatible isomorphisms to both projections. -/
@[blueprint "representable_proper_dm_morphism.relative_diagonal.iso_equiv"]
theorem relativeStackDiagonal_projectionIsos {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) :
    ∃ (eA : relativeStackDiagonal.{u, u + 1} f.left ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left ≅ 𝟙 X.X.toSchPseudofunctor)
      (eB : relativeStackDiagonal.{u, u + 1} f.left ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left ≅ 𝟙 X.X.toSchPseudofunctor),
      eA.hom ▷ f.left =
        (α_ (relativeStackDiagonal.{u, u + 1} f.left)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left) f.left).hom ≫
          (relativeStackDiagonal.{u, u + 1} f.left) ◁
            (twoFibreProductComm.{u, u + 1} f.left f.left).hom ≫
          (α_ (relativeStackDiagonal.{u, u + 1} f.left)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left) f.left).inv ≫
          eB.hom ▷ f.left := by
  obtain ⟨eA, eB, he⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} f.left f.left X.X.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at he
  exact ⟨eA, eB, he⟩

end HodgeAtoms.Stack

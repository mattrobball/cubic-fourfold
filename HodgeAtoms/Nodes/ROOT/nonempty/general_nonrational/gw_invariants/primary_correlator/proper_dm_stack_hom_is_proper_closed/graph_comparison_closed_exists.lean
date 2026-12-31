module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The 2-universal property gives the comparison morphism from the fibre product over `Y` to
the fibre product over `B`, together with its compatibility with both projections. -/
@[blueprint "proper_dm_stack_hom_closed_graph_comparison_exists"]
theorem properDMStack_hom_graphComparison_exists {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y) {W : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom W Y.X) :
    ∃ L : StackInGroupoids.Hom (twoFibreProductStack p.left t)
        (twoFibreProductStack X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)),
      Nonempty (((show (twoFibreProductStack p.left t).toSchPseudofunctor ⟶
            (twoFibreProductStack X.toBase
              (Pseudofunctor.StrongTrans.vcomp t Y.toBase)).toSchPseudofunctor from L) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t) ∧
      Nonempty (((show (twoFibreProductStack p.left t).toSchPseudofunctor ⟶
            (twoFibreProductStack X.toBase
              (Pseudofunctor.StrongTrans.vcomp t Y.toBase)).toSchPseudofunctor from L) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) := by
  have hBaseCone :
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t ≫ X.toBase ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t ≫
          Pseudofunctor.StrongTrans.vcomp t Y.toBase := by
    rw [← show (p.left : StackInGroupoids.Hom X.X Y.X).vcomp Y.toBase = X.toBase from Over.w p]
    calc
      _ ≅ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t ≫ p.left) ≫ Y.toBase :=
        (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t) p.left Y.toBase).symm
      _ ≅ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t ≫ t) ≫ Y.toBase :=
        CategoryTheory.Bicategory.whiskerRightIso (twoFibreProductComm p.left t) Y.toBase
      _ ≅ _ := α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) t Y.toBase
  have hUniversal :=
    twoFibreProduct_universal.{u, u + 1, u, u + 1}
      (f := X.toBase) (g := Pseudofunctor.StrongTrans.vcomp t Y.toBase)
      (K := (twoFibreProductStack p.left t).toSchPseudofunctor)
  obtain ⟨L, hFst, hSnd, _⟩ :=
    hUniversal.1 (TauCeti.Stack.twoFiberProduct.fst p.left t) (TauCeti.Stack.twoFiberProduct.snd p.left t) hBaseCone
  exact ⟨L, ⟨hFst⟩, ⟨hSnd⟩⟩

end HodgeAtoms.Stack

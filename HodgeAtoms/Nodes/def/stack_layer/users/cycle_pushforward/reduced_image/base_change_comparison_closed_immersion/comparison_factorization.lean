module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.comparison_is_fibrewise_equiv

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- There is a fibrewise equivalence into a base change of `ιW` over `H`. -/
@[blueprint "reduced_image.base_change_comparison_closed_immersion.comparison_factorization"]
theorem exists_comparison_baseChange_factorization
    {W X V Y H : StackInGroupoids.{u}}
    (ιW : StackInGroupoids.Hom W X) (ιV : StackInGroupoids.Hom V Y)
    (f : StackInGroupoids.Hom W V) (p : StackInGroupoids.Hom X Y)
    (e : (((show W.toSchPseudofunctor ⟶ V.toSchPseudofunctor from f) ≫
        (show V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from ιV)) ≅
      ((show W.toSchPseudofunctor ⟶ X.toSchPseudofunctor from ιW) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p))))
    (hιV : ∀ S : Scheme.{u},
      (ιV.app ⟨Opposite.op S⟩).toFunctor.Faithful ∧
        (ιV.app ⟨Opposite.op S⟩).toFunctor.Full)
    (t : StackInGroupoids.Hom H V) :
    ∃ (E : StackInGroupoids.Hom (twoFibreProductStack f t)
        (twoFibreProductStack ιW
          (show StackInGroupoids.Hom
            (twoFibreProductStack p (Pseudofunctor.StrongTrans.vcomp t ιV)) X from
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
              (Pseudofunctor.StrongTrans.vcomp t ιV)))),
      StackInGroupoids.Hom.IsFiberwiseEquiv E ∧
      Nonempty (((E ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ιW
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
            (Pseudofunctor.StrongTrans.vcomp t ιV))) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          (Pseudofunctor.StrongTrans.vcomp t ιV)) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) := by
  obtain ⟨_, E, _, _, _, _, hhT, _, _, hE⟩ :=
    HodgeAtoms.Stack.comparison_is_fibrewise_equiv_of_fullyFaithful_base
      ιW ιV f p e hιV t
  exact ⟨E, hE, ⟨hhT⟩⟩

end HodgeAtoms.Stack

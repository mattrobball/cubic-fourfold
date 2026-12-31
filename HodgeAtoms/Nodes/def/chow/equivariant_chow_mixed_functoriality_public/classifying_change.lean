module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Isomorphic morphisms have equivalent 2-fibre products, compatibly with the first projections. -/
theorem StackOver.exists_twoFibreProduct_equiv_of_iso_right {S : Scheme.{u}} {X Z B : StackOver S}
    (q : StackOver.Hom X Z) (c c' : StackOver.Hom B Z)
    (η : (show B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from c.left) ≅
      (show B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from c'.left)) :
    ∃ e : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q c'),
      e.left.IsFiberwiseEquiv ∧
      Nonempty
        ((show (StackOver.twoFibreProduct q c).X.toSchPseudofunctor ⟶
              (StackOver.twoFibreProduct q c').X.toSchPseudofunctor from e.left) ≫
          (show (StackOver.twoFibreProduct q c').X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (StackOver.twoFibreProductFst q c').left) ≅
          (show (StackOver.twoFibreProduct q c).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (StackOver.twoFibreProductFst q c).left)) := by
  let qL := show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left
  let c₁ := show B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from c.left
  let c₂ := show B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from c'.left
  let κ : B.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := 𝟙 _
  let θ : c₁ ≅ κ ≫ c₂ := η ≪≫ (Bicategory.leftUnitor c₂).symm
  let m := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} qL κ θ
  let i := TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} qL κ θ
  have hstr : ∀ (T : Scheme.{u})
      (x : (StackOver.twoFibreProduct q c).X.toSchPseudofunctor.obj (.mk (op T))),
      (StackOver.twoFibreProduct q c').str ((m.app (.mk (op T))).toFunctor.obj x) =
        (StackOver.twoFibreProduct q c).str x := by
    intro T x
    exact ((StackOver.Hom.str_app (StackOver.twoFibreProductFst q c') T _).symm.trans
      (StacksBridge.str_eq_of_hom X ((i.hom.as.app (.mk (op T))).toNatTrans.app x))).trans
      (StackOver.Hom.str_app (StackOver.twoFibreProductFst q c) T x)
  refine ⟨StackOver.Hom.mk' m hstr, ?_, ⟨i⟩⟩
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => ?_
  have : (κ.app (.mk (op T))).toFunctor.IsEquivalence := by
    change (𝟭 _).IsEquivalence
    infer_instance
  exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app qL κ θ _

end HodgeAtoms.Stack

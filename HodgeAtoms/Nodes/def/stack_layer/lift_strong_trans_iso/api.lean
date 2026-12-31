module

public import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import all HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Lowering the component of `liftStrongTransIso α` recovers the component of `α`. -/
lemma liftStrongTransIso_hom_app_down {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{0, 1}} {η ξ : F ⟶ G} (α : η ≅ ξ) (t : B) (x : F.obj t) :
    (((liftStrongTransIso α).hom.as.app t).toNatTrans.app x).down =
      (α.hom.as.app t).toNatTrans.app x := by
  dsimp only [liftStrongTransIso, Pseudofunctor.StrongTrans.isoMk]
  rfl

/-- Lowering the inverse component of `liftStrongTransIso α` recovers the inverse component of `α`. -/
lemma liftStrongTransIso_inv_app_down {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{0, 1}} {η ξ : F ⟶ G} (α : η ≅ ξ) (t : B) (x : F.obj t) :
    (((liftStrongTransIso α).inv.as.app t).toNatTrans.app x).down =
      (α.inv.as.app t).toNatTrans.app x := by
  dsimp only [liftStrongTransIso, Pseudofunctor.StrongTrans.isoMk]
  rfl

end HodgeAtoms.Stack

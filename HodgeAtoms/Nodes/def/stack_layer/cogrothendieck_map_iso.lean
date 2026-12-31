module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public section

open CategoryTheory Opposite
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

universe w v u₁ v₁

namespace HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}

/-- An isomorphism of strong transformations induces a vertical isomorphism of the functors
on total categories. -/
@[blueprint "cogrothendieck_map_iso"]
noncomputable def coGrothendieckMapIso {a b : F ⟶ G} (i : a ≅ b) :
    Pseudofunctor.CoGrothendieck.map a ≅ Pseudofunctor.CoGrothendieck.map b :=
  NatIso.ofComponents
    (fun x => (Pseudofunctor.CoGrothendieck.ι G x.base).mapIso
      { hom := (i.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber
        inv := (i.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber
        hom_inv_id := congrArg (fun m => (m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
          i.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
          i.inv_hom_id })
    (fun {x y} f => by
      have hm : (i.hom.as.app ⟨op x.base⟩).toNatTrans.app
              ((F.map f.base.op.toLoc).toFunctor.obj y.fiber) ≫
            (b.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber =
          (a.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber ≫
            (G.map f.base.op.toLoc).toFunctor.map
              ((i.hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) :=
        congrArg (fun m => m.toNatTrans.app y.fiber) (i.hom.as.naturality f.base.op.toLoc)
      have hn := (i.hom.as.app ⟨op x.base⟩).toNatTrans.naturality f.fiber
      refine (comp_ι_map_eq _ _).trans (Eq.trans ?_ (ι_map_comp_eq _ _).symm)
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      refine Eq.trans ?_ (Category.comp_id _).symm
      change ((a.app ⟨op x.base⟩).toFunctor.map f.fiber ≫
            (a.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
          (G.map f.base.op.toLoc).toFunctor.map
            ((i.hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) =
        (i.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
          (b.app ⟨op x.base⟩).toFunctor.map f.fiber ≫
          (b.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber
      rw [Category.assoc, ← hm]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _)))

/-- The components of `coGrothendieckMapIso` are the vertical morphisms given by the components
of the isomorphism of strong transformations. -/
theorem coGrothendieckMapIso_hom_app {a b : F ⟶ G} (i : a ≅ b) (x : F.CoGrothendieck) :
    (coGrothendieckMapIso i).hom.app x =
      (Pseudofunctor.CoGrothendieck.ι G x.base).map
        ((i.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := by
  rfl

end HodgeAtoms.Stack

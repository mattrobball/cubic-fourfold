module
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section
open CategoryTheory Opposite MonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
structure IsPicardUnitSection (R : D ⥤ P.CoGrothendieck) : Prop where
  obj : ∀ x : D, letI := L.monoidal x
    R.obj x = (⟨x, 𝟙_ (P.obj ⟨op x⟩)⟩ : P.CoGrothendieck)
  map : ∀ {x y : D} (f : x ⟶ y),
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Dᵒᵖ} (g : c ⟶ d),
      (P.map g).toFunctor.Monoidal)
    HEq (R.map f) (Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
      (X := ⟨x, 𝟙_ (P.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩) f
      (Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor))

set_option backward.isDefEq.respectTransparency false in
theorem exists_picardTotalUnit : ∃ R : D ⥤ P.CoGrothendieck, IsPicardUnitSection L R := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Dᵒᵖ} (g : c ⟶ d),
    (P.map g).toFunctor.Monoidal)
  let obj : D → P.CoGrothendieck := fun x => ⟨x, 𝟙_ (P.obj ⟨op x⟩)⟩
  let arrow : ∀ {x y : D}, (x ⟶ y) → (obj x ⟶ obj y) :=
    fun f => ⟨f, Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor⟩
  refine ⟨{ obj := obj, map := arrow, map_id := ?_, map_comp := ?_ },
    ⟨fun _ => rfl, fun _ => HEq.rfl⟩⟩
  · intro x
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    have h := (L.restrictionIdMonoidal x).unit
    have hi := Cat.Hom.hom_inv_id_toNatTrans_app (P.mapId ⟨op x⟩) (𝟙_ (P.obj ⟨op x⟩))
    change Functor.LaxMonoidal.ε (P.map (𝟙 (LocallyDiscrete.mk (op x)))).toFunctor =
      (P.mapId ⟨op x⟩).inv.toNatTrans.app _
    rw [← Category.comp_id (Functor.LaxMonoidal.ε _), ← hi, ← Category.assoc, h]
    exact Category.id_comp _
  · intro x y z f g
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    have h := (L.restrictionCompMonoidal g f).unit
    have hi := Cat.Hom.hom_inv_id_toNatTrans_app (P.mapComp g.op.toLoc f.op.toLoc)
      (𝟙_ (P.obj ⟨op z⟩))
    change Functor.LaxMonoidal.ε (P.map (g.op.toLoc ≫ f.op.toLoc)).toFunctor =
      Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor ≫
        (P.map f.op.toLoc).toFunctor.map (Functor.LaxMonoidal.ε (P.map g.op.toLoc).toFunctor) ≫
        (P.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app _
    rw [← Category.comp_id (Functor.LaxMonoidal.ε _), ← hi, ← Category.assoc, h, ← Category.assoc]
    rfl

end HodgeAtoms.Stack.CotangentLocal

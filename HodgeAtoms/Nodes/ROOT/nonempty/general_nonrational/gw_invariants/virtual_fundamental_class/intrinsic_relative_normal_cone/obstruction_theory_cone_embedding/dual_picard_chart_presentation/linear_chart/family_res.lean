module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.picard_stack_additive_morphism

public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (LP : StructureSheafLinearPicardStack J O P)
  (LQ : StructureSheafLinearPicardStack J O Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "rP(" f ")" => (P.map (f).op.toLoc).toFunctor
local notation "rQ(" f ")" => (Q.map (f).op.toLoc).toFunctor
local notation "rF(" f ")" => (F.toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans

/-- A Picard morphism respecting scalar restriction carries a commutative
square of section comparisons to the corresponding square in the target. -/
theorem chartScalar_map_res (K : PicardStackScalarCompatibility LP LQ F)
    {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U))
    (x y : P.obj ⟨op U⟩) (u v : P.obj ⟨op V⟩)
    (i : u ⟶ rP(f).obj x) (j : v ⟶ rP(f).obj y)
    (e : (LP.scalar U s).obj x ⟶ y)
    (d : (LP.scalar V (O.obj.map f.op s)).obj u ⟶ v) :
    let t := O.obj.map f.op s
    (LP.scalar V t).map i ≫ (LP.scalarRestriction f s).inv.app x ≫ rP(f).map e = d ≫ j →
    (LQ.scalar V t).map (F₀(V).map i ≫ rF(f).app x) ≫
        (LQ.scalarRestriction f s).inv.app (F₀(U).obj x) ≫
        rQ(f).map ((K.scalarIso U s).inv.app x ≫ F₀(U).map e) =
      ((K.scalarIso V t).inv.app u ≫ F₀(V).map d) ≫ F₀(V).map j ≫ rF(f).app y := by
  intro t h
  have hn := (K.scalarIso V t).hom.naturality i
  change F₀(V).map ((LP.scalar V t).map i) ≫ (K.scalarIso V t).hom.app (rP(f).obj x) =
    (K.scalarIso V t).hom.app u ≫ (LQ.scalar V t).map (F₀(V).map i) at hn
  have hrF := rF(f).naturality e
  change F₀(V).map (rP(f).map e) ≫ rF(f).app y =
    rF(f).app ((LP.scalar U s).obj x) ≫ rQ(f).map (F₀(U).map e) at hrF
  have h2 : (K.scalarIso V t).hom.app (rP(f).obj x) ≫
        (LQ.scalar V t).map (rF(f).app x) ≫
        (LQ.scalarRestriction f s).inv.app (F₀(U).obj x) =
      F₀(V).map ((LP.scalarRestriction f s).inv.app x) ≫
        rF(f).app ((LP.scalar U s).obj x) ≫
        rQ(f).map ((K.scalarIso U s).hom.app x) := by
    have hpre := congrArg (fun g => F₀(V).map ((LP.scalarRestriction f s).inv.app x) ≫ g ≫
      (LQ.scalarRestriction f s).inv.app (F₀(U).obj x)) (K.restriction f s x)
    simp only [Category.assoc] at hpre
    rw [← Category.assoc (F₀(V).map ((LP.scalarRestriction f s).inv.app x))
        (F₀(V).map ((LP.scalarRestriction f s).hom.app x)),
      ← CategoryTheory.Functor.map_comp (F₀(V)) ((LP.scalarRestriction f s).inv.app x)
        ((LP.scalarRestriction f s).hom.app x),
      Iso.inv_hom_id_app (LP.scalarRestriction f s) x,
      CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app (LQ.scalarRestriction f s) (F₀(U).obj x),
      show rQ(f).map ((K.scalarIso U s).hom.app x) ≫
          𝟙 ((LQ.scalar U s ⋙ rQ(f)).obj (F₀(U).obj x)) =
        rQ(f).map ((K.scalarIso U s).hom.app x) from Category.comp_id _] at hpre
    exact hpre
  have hn_assoc {Z : Q.obj ⟨op V⟩}
      (g : (LQ.scalar V t).obj (F₀(V).obj (rP(f).obj x)) ⟶ Z) :
      (K.scalarIso V t).hom.app u ≫ (LQ.scalar V t).map (F₀(V).map i) ≫ g =
        F₀(V).map ((LP.scalar V t).map i) ≫ (K.scalarIso V t).hom.app (rP(f).obj x) ≫ g := by
    rw [← Category.assoc ((K.scalarIso V t).hom.app u) ((LQ.scalar V t).map (F₀(V).map i)),
      ← hn, Category.assoc]
  have h2_assoc {Z : Q.obj ⟨op V⟩}
      (g : rQ(f).obj ((LQ.scalar U s).obj (F₀(U).obj x)) ⟶ Z) :
      (K.scalarIso V t).hom.app (rP(f).obj x) ≫ (LQ.scalar V t).map (rF(f).app x) ≫
          (LQ.scalarRestriction f s).inv.app (F₀(U).obj x) ≫ g =
        F₀(V).map ((LP.scalarRestriction f s).inv.app x) ≫
          rF(f).app ((LP.scalar U s).obj x) ≫
          rQ(f).map ((K.scalarIso U s).hom.app x) ≫ g := by
    rw [← Category.assoc ((LQ.scalar V t).map (rF(f).app x))
        ((LQ.scalarRestriction f s).inv.app (F₀(U).obj x)),
      ← Category.assoc ((K.scalarIso V t).hom.app (rP(f).obj x))
        ((LQ.scalar V t).map (rF(f).app x) ≫ (LQ.scalarRestriction f s).inv.app (F₀(U).obj x)),
      h2, Category.assoc, Category.assoc]
  have hrF_assoc :
      F₀(V).map ((LP.scalar V t).map i ≫ (LP.scalarRestriction f s).inv.app x) ≫
          rF(f).app ((LP.scalar U s).obj x) ≫ rQ(f).map (F₀(U).map e) =
        F₀(V).map ((LP.scalar V t).map i ≫ (LP.scalarRestriction f s).inv.app x ≫
          rP(f).map e) ≫ rF(f).app y := by
    rw [← hrF,
      ← Category.assoc (F₀(V).map ((LP.scalar V t).map i ≫ (LP.scalarRestriction f s).inv.app x))
        (F₀(V).map (rP(f).map e)),
      ← Functor.map_comp, Category.assoc]
  apply (cancel_epi ((K.scalarIso V t).hom.app u)).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [hn_assoc, h2_assoc, Iso.hom_inv_id_app_assoc,
    ← Category.assoc (F₀(V).map ((LP.scalar V t).map i))
      (F₀(V).map ((LP.scalarRestriction f s).inv.app x)),
    ← CategoryTheory.Functor.map_comp (F₀(V)) ((LP.scalar V t).map i)
      ((LP.scalarRestriction f s).inv.app x),
    ← Category.assoc (rQ(f).map ((K.scalarIso U s).hom.app x))
      (rQ(f).map ((K.scalarIso U s).inv.app x)),
    ← CategoryTheory.Functor.map_comp (rQ(f)) ((K.scalarIso U s).hom.app x)
      ((K.scalarIso U s).inv.app x),
    ← CategoryTheory.Functor.map_comp (rQ(f))
      (((K.scalarIso U s).hom.app x) ≫ ((K.scalarIso U s).inv.app x)) (F₀(U).map e),
    Category.assoc ((K.scalarIso U s).hom.app x) ((K.scalarIso U s).inv.app x) (F₀(U).map e),
    Iso.hom_inv_id_app_assoc (K.scalarIso U s) x,
    ← Category.assoc (F₀(V).map d) (F₀(V).map j),
    ← CategoryTheory.Functor.map_comp (F₀(V)) d j,
    hrF_assoc, h]

end HodgeAtoms.Stack

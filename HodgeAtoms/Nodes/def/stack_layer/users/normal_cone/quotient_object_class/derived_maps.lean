module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.locally_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections

/-!
# Action of derived Picard map assignments on cokernel classes

For a derived Picard assignment `IsDerivedPicardAssignment J trunc L H h maps chain` with
`H K = PicardStackDiagram.ofArrow J (trunc.obj K)`, we show:
- isomorphic Picard stack morphisms induce the same cokernel class;
- any Picard stack morphism preserves equality of cokernel classes (so it descends to a map on
  classes);
- on `L.map f` for a morphism `f : K ⟶ K'`, the class of `(maps (L.map f))` applied to `x` is
  the image of the class of `x` under `cokernel.map` of `trunc.map f`;
- on identities and composites of derived maps, the classes act as the identity and compose;
- equal derived maps induce equal classes.
-/

public section

universe u v w ux vx ud vd

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Two isomorphic additive morphisms between quotient Picard stack diagrams send every object
to objects with the same cokernel class. -/
theorem quotientObjectClass_eq_of_picardStackMorphism_isIsomorphic
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    {h₁ : (PicardStackDiagram.ofArrow J d).Transition}
    {h₂ : (PicardStackDiagram.ofArrow J e).Transition}
    {F G : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e) h₁ h₂}
    (hFG : F.IsIsomorphic G) (U : C)
    (x : sliceQuotientObjects J d.left d.right d.hom U) :
    quotientObjectClass U ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectClass U ((G.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) := by
  obtain ⟨mod, _, _⟩ := hFG
  exact quotientObjectClass_eq_of_hom U ((mod.app ⟨op U⟩).toNatTrans.app x)

/-- Any additive morphism between quotient Picard stack diagrams sends objects with equal
cokernel classes to objects with equal cokernel classes. -/
theorem quotientObjectClass_picardStackMorphism_eq_of_class_eq
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    {h₁ : (PicardStackDiagram.ofArrow J d).Transition}
    {h₂ : (PicardStackDiagram.ofArrow J e).Transition}
    (F : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e) h₁ h₂) (U : C)
    {x y : sliceQuotientObjects J d.left d.right d.hom U}
    (hxy : quotientObjectClass U x = quotientObjectClass U y) :
    quotientObjectClass U ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectClass U ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) := by
  obtain ⟨S, hS, hiso⟩ := quotientObjectClass_locally_iso U x y hxy
  let Q' := Limits.cokernel e.hom
  let F' : Cᵒᵖ ⥤ Type w := Q'.obj ⋙ forget AddCommGrpCat.{w}
  have hF' : Presieve.IsSheaf J F' := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj Q').property
  apply (hF' S hS).isSeparatedFor.ext
  intro V g hg
  obtain ⟨e_g⟩ := hiso g hg
  change Q'.obj.map g.op (quotientObjectClass U ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj x)) =
    Q'.obj.map g.op (quotientObjectClass U ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj y))
  rw [← quotientObjectClass_pullback g ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj x),
      ← quotientObjectClass_pullback g ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj y)]
  have hnatX : QuotientObject.pullback J e.left e.right e.hom g
        ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) ⟶
      (F.toStrongTrans.app ⟨op V⟩).toFunctor.obj
        (QuotientObject.pullback J d.left d.right d.hom g x) :=
    (F.toStrongTrans.naturality g.op.toLoc).inv.toNatTrans.app x
  have hnatY : QuotientObject.pullback J e.left e.right e.hom g
        ((F.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) ⟶
      (F.toStrongTrans.app ⟨op V⟩).toFunctor.obj
        (QuotientObject.pullback J d.left d.right d.hom g y) :=
    (F.toStrongTrans.naturality g.op.toLoc).inv.toNatTrans.app y
  have hmap : (F.toStrongTrans.app ⟨op V⟩).toFunctor.obj
        (QuotientObject.pullback J d.left d.right d.hom g x) ⟶
      (F.toStrongTrans.app ⟨op V⟩).toFunctor.obj
        (QuotientObject.pullback J d.left d.right d.hom g y) :=
    (F.toStrongTrans.app ⟨op V⟩).toFunctor.map e_g.hom
  exact (quotientObjectClass_eq_of_hom V hnatX).trans
    ((quotientObjectClass_eq_of_hom V hmap).trans (quotientObjectClass_eq_of_hom V hnatY).symm)

section Assignment

variable {X : Type ux} {D : Type ud} [Category.{vx} X] [Category.{vd} D]
  {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {L : X ⥤ D}
  {h : ∀ K, (PicardStackDiagram.ofArrow J (trunc.obj K)).Transition}
  {maps : PicardStackDiagram.LocalizedMaps
    (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h L.obj}
  {chain : ∀ {K K'}, (K ⟶ K') →
    (PicardStackDiagram.ofArrow J (trunc.obj K)).Hom
      (PicardStackDiagram.ofArrow J (trunc.obj K')) (h K) (h K')}

/-- For a morphism `f : K ⟶ K'` in `X`, the cokernel class of `(maps (L.map f))` applied to `x`
equals the image of the cokernel class of `x` under `cokernel.map` of `trunc.map f`. -/
theorem quotientObjectClass_derivedMap_of_chain
    (hAssign : IsDerivedPicardAssignment J trunc L
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h (@maps) (@chain))
    {K K' : X} (f : K ⟶ K') (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    quotientObjectClass U (((maps (L.map f)).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      (cokernel.map (trunc.obj K).hom (trunc.obj K').hom
        (trunc.map f).left (trunc.map f).right (trunc.map f).w).hom.app (op U)
        (quotientObjectClass U x) := by
  have hh : h = fun K => quotientPicardRestriction J (trunc.obj K) :=
    funext fun K => eq_of_heq (Sigma.mk.inj (hAssign.1 K)).2
  subst hh
  have h1 : quotientObjectClass U (((maps (L.map f)).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectClass U (((chain f).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) :=
    quotientObjectClass_eq_of_picardStackMorphism_isIsomorphic (hAssign.2.2.1 f) U x
  obtain ⟨g, hg, hheq⟩ := hAssign.2.1 f
  have hcg : chain f = g := eq_of_heq hheq
  have happ : ((chain f).toStrongTrans.app ⟨op U⟩).toFunctor =
      QuotientObject.slicePushforward (trunc.map f).left (trunc.map f).right
        (trunc.map f).w.symm U := by
    rw [hcg]
    exact hg.app_eq U
  rw [h1, happ]
  exact quotientObjectClass_slicePushforward (trunc.map f).left (trunc.map f).right
    (trunc.map f).w.symm U x

/-- For composable derived maps `α` and `β`, the cokernel class of `maps (α ≫ β)` applied to `x`
equals the cokernel class of `maps β` applied to `(maps α) x`. -/
theorem quotientObjectClass_derivedMap_comp
    (hAssign : IsDerivedPicardAssignment J trunc L
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h (@maps) (@chain))
    {K K' K'' : X} (α : L.obj K ⟶ L.obj K') (β : L.obj K' ⟶ L.obj K'') (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    quotientObjectClass U (((maps (α ≫ β)).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectClass U (((maps β).toStrongTrans.app ⟨op U⟩).toFunctor.obj
        (((maps α).toStrongTrans.app ⟨op U⟩).toFunctor.obj x)) :=
  quotientObjectClass_eq_of_picardStackMorphism_isIsomorphic (hAssign.2.2.2.2.1 α β) U x

/-- For an identity derived map `𝟙 (L.obj K)`, the cokernel class of `maps (𝟙 (L.obj K))` applied
to `x` equals the cokernel class of `x`. -/
theorem quotientObjectClass_derivedMap_id
    (hAssign : IsDerivedPicardAssignment J trunc L
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h (@maps) (@chain))
    (K : X) (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    quotientObjectClass U (((maps (𝟙 (L.obj K))).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectClass U x :=
  quotientObjectClass_eq_of_picardStackMorphism_isIsomorphic (hAssign.2.2.2.1 K) U x

/-- Equal derived maps `α = β` induce equal cokernel classes on any object `x`. -/
theorem quotientObjectClass_derivedMap_congr
    {K K' : X} {α β : L.obj K ⟶ L.obj K'} (hαβ : α = β) (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    quotientObjectClass U (((maps α).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectClass U (((maps β).toStrongTrans.app ⟨op U⟩).toFunctor.obj x) := by
  subst hαβ
  rfl

end Assignment

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.value
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_homology

/-!
# Derived maps and values of quotient objects

A derived Picard assignment gives maps between the quotient stacks of the arrows of complexes. On
the values of objects in a functor on the derived category they act by that functor.
-/

public section

set_option autoImplicit false

universe u v w ux vx ud vd

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {X : Type ux} {D : Type ud} [Category.{vx} X] [Category.{vd} D]
  {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {L : X ⥤ D}
  {h : ∀ K, (PicardStackDiagram.ofArrow J (trunc.obj K)).Transition}

/-- The object to which the map assigned to a morphism `φ` takes a quotient object. -/
noncomputable def localizedMapObj
    (maps : PicardStackDiagram.LocalizedMaps
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h L.obj)
    {K K' : X} (φ : L.obj K ⟶ L.obj K') (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    sliceQuotientObjects J (trunc.obj K').left (trunc.obj K').right (trunc.obj K').hom U :=
  ((maps φ).toStrongTrans.app ⟨op U⟩).toFunctor.obj x

/-- The object to which the map assigned to `φ` takes `x` is its value on `x`. -/
theorem localizedMapObj_eq
    (maps : PicardStackDiagram.LocalizedMaps
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h L.obj)
    {K K' : X} (φ : L.obj K ⟶ L.obj K') (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    localizedMapObj maps φ U x = ((maps φ).toStrongTrans.app ⟨op U⟩).toFunctor.obj x := by
  rfl

variable {maps : PicardStackDiagram.LocalizedMaps
    (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h L.obj}
  {chain : ∀ {K K'}, (K ⟶ K') →
    (PicardStackDiagram.ofArrow J (trunc.obj K)).Hom
      (PicardStackDiagram.ofArrow J (trunc.obj K')) (h K) (h K')}

/-- Let `H` be a functor on the target of the localization and `γ` maps from the cokernels of the
truncated arrows to its values, natural for maps of complexes. For objects `P` and `P'` with
isomorphisms to the images of complexes `K` and `K'`, the map assigned to `ψ : P ⟶ P'` acts on
values in `H P` and `H P'` by `H ψ`. -/
theorem quotientObjectValue_localizedMapObj
    (hAssign : IsDerivedPicardAssignment J trunc L
      (fun K => PicardStackDiagram.ofArrow J (trunc.obj K)) h (@maps) (@chain))
    (H : D ⥤ Sheaf J AddCommGrpCat.{w})
    (γ : ∀ K, cokernel (trunc.obj K).hom ⟶ H.obj (L.obj K))
    (hγ : ∀ {K K' : X} (f : K ⟶ K'),
      cokernel.map (trunc.obj K).hom (trunc.obj K').hom (trunc.map f).left (trunc.map f).right
        (trunc.map f).w ≫ γ K' = γ K ≫ H.map (L.map f))
    (hL : ∀ {K K' : X} (φ : L.obj K ⟶ L.obj K'),
      ∃ (M : X) (g : K ⟶ M) (s : K' ⟶ M), IsIso (L.map s) ∧ φ ≫ L.map s = L.map g)
    {K K' : X} {P P' : D} (e : L.obj K ≅ P) (e' : L.obj K' ≅ P') (ψ : P ⟶ P') (U : C)
    (x : sliceQuotientObjects J (trunc.obj K).left (trunc.obj K).right (trunc.obj K).hom U) :
    quotientObjectValue (γ K' ≫ H.map e'.hom) U
        (localizedMapObj maps (e.hom ≫ ψ ≫ e'.inv) U x) =
      (H.map ψ).hom.app (op U) (quotientObjectValue (γ K ≫ H.map e.hom) U x) := by
  rw [quotientObjectValue_comp, quotientObjectValue_comp, quotientObjectValue_eq,
    quotientObjectValue_eq, localizedMapObj_eq]
  have h₁ := quotientObjectClass_derivedMap_of_functor hAssign H γ hγ (e.hom ≫ ψ ≫ e'.inv)
    (hL _) U x
  refine (congrArg ((H.map e'.hom).hom.app (op U)) h₁).trans ?_
  have h₂ : H.map (e.hom ≫ ψ ≫ e'.inv) ≫ H.map e'.hom = H.map e.hom ≫ H.map ψ := by
    rw [← H.map_comp, ← H.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op U)) h₂) _

end HodgeAtoms.Stack

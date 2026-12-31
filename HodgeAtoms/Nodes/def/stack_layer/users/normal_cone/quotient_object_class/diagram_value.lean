module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_value

/-!
# Values of objects of a stack equal to the quotient stack of a truncated arrow

Maps equal to the maps of a derived Picard assignment, up to the identification of their source and
target with quotient stacks, act on the values of objects in a functor on the derived category.
-/

public section

set_option autoImplicit false

universe u v w ux vx ud vd

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The value, under a map from the cokernel of an arrow to a sheaf, of an object of a pseudofunctor
equal to the quotient stack of the arrow. -/
noncomputable def diagramValue {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J a).diagram) {F : Sheaf J AddCommGrpCat.{w}}
    (γ : cokernel a.hom ⟶ F) (U : C) (x : Pic.obj ⟨op U⟩) : F.obj.obj (op U) :=
  quotientObjectValue γ U (show sliceQuotientObjects J a.left a.right a.hom U from
    Eq.mp (congrArg (fun P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat =>
      (P.obj ⟨op U⟩ : Type _)) hP) x)

/-- For the quotient stack itself the value is the one of the quotient object. -/
theorem diagramValue_rfl {a : Arrow (Sheaf J AddCommGrpCat.{w})} {F : Sheaf J AddCommGrpCat.{w}}
    (γ : cokernel a.hom ⟶ F) (U : C) (x : sliceQuotientObjects J a.left a.right a.hom U) :
    diagramValue (a := a) rfl γ U x = quotientObjectValue γ U x := by
  rfl

/-- The value of the image of `x` under a map to a pseudofunctor equal to the quotient stack of the
arrow is the value of its image under the corresponding map to the quotient stack. -/
theorem diagramValue_of_heq {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    {Pic S : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J a).diagram) {F : Sheaf J AddCommGrpCat.{w}}
    (γ : cokernel a.hom ⟶ F) (c : S ⟶ Pic) (f : S ⟶ (PicardStackDiagram.ofArrow J a).diagram)
    (hf : HEq f c) (U : C) (x : S.obj ⟨op U⟩) :
    diagramValue hP γ U ((c.app ⟨op U⟩).toFunctor.obj x) =
      quotientObjectValue γ U (show sliceQuotientObjects J a.left a.right a.hom U from
        (f.app ⟨op U⟩).toFunctor.obj x) := by
  subst hP
  obtain rfl := eq_of_heq hf
  rfl

variable {X : Type ux} {D : Type ud} [Category.{vx} X] [Category.{vd} D]
  {trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {L : X ⥤ D}
  {Dg : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (Dg K).Transition}
  {maps : PicardStackDiagram.LocalizedMaps Dg h L.obj}
  {chain : ∀ {K K'}, (K ⟶ K') → (Dg K).Hom (Dg K') (h K) (h K')}

/-- Let `H` be a functor on the target of the localization and `γ` maps from the cokernels of the
truncated arrows to its values, natural for maps of complexes, and let `K` and `K'` represent `P`
and `P'`. A map between stacks equal to the quotient stacks of the truncated arrows of `K` and `K'`
which is, up to these equalities, the map assigned to `ψ : P ⟶ P'` acts on values in `H P` and
`H P'` by `H ψ`. -/
theorem diagramValue_map
    (hAssign : IsDerivedPicardAssignment J trunc L Dg h (@maps) (@chain))
    (H : D ⥤ Sheaf J AddCommGrpCat.{w})
    (γ : ∀ K, cokernel (trunc.obj K).hom ⟶ H.obj (L.obj K))
    (hγ : ∀ {K K' : X} (f : K ⟶ K'),
      cokernel.map (trunc.obj K).hom (trunc.obj K').hom (trunc.map f).left (trunc.map f).right
        (trunc.map f).w ≫ γ K' = γ K ≫ H.map (L.map f))
    (hL : ∀ {K K' : X} (φ : L.obj K ⟶ L.obj K'),
      ∃ (M : X) (g : K ⟶ M) (s : K' ⟶ M), IsIso (L.map s) ∧ φ ≫ L.map s = L.map g)
    {K K' : X} {P P' : D} (e : L.obj K ≅ P) (e' : L.obj K' ≅ P') (ψ : P ⟶ P')
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J (trunc.obj K)).diagram)
    (hP' : Pic' = (PicardStackDiagram.ofArrow J (trunc.obj K')).diagram) (α : Pic ⟶ Pic')
    (hα : HEq α (maps (e.hom ≫ ψ ≫ e'.inv)).toStrongTrans) (U : C) (x : Pic.obj ⟨op U⟩) :
    diagramValue hP' (γ K' ≫ H.map e'.hom) U ((α.app ⟨op U⟩).toFunctor.obj x) =
      (H.map ψ).hom.app (op U) (diagramValue hP (γ K ≫ H.map e.hom) U x) := by
  obtain rfl : Dg = fun K => PicardStackDiagram.ofArrow J (trunc.obj K) :=
    funext fun K => congrArg Sigma.fst (hAssign.1 K)
  subst hP hP'
  obtain rfl := eq_of_heq hα
  exact (congrArg (quotientObjectValue (γ K' ≫ H.map e'.hom) U)
    (localizedMapObj_eq maps (e.hom ≫ ψ ≫ e'.inv) U x).symm).trans
      (quotientObjectValue_localizedMapObj hAssign H γ hγ hL e e' ψ U x)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_torsor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A torsor over a scheme `B` over `S`, as a point of the classifying stack over `B`. -/
noncomputable def torsorPoint {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S)
    (y : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ :=
  SliceExtension.mk (F := quotientSlice G.X (Over.mk (𝟙 S))) B.hom y

/-- The point of the classifying stack given by a torsor is the torsor with the structure map of
its base. -/
theorem torsorPoint_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S)
    (y : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    torsorPoint G B y = SliceExtension.mk (F := quotientSlice G.X (Over.mk (𝟙 S))) B.hom y := by
  rfl

/-- The cone of a marked square lies over the point of the base given by the test. -/
theorem MarkedSectionSquare.map_cone {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {hF : ∀ V, IsGroupoid (F.obj ⟨V⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)} {L : Over S ⥤ F.CoGrothendieck}
    {t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F}
    {e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L}
    {U B : Over S} {p : U ⟶ B} {y : F.obj ⟨op B⟩} {ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck)}
    {c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F}
    (sq : MarkedSectionSquare F hF hStk L t e U B p y ε c)
    (x : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck) :
    ∃ h, (totalProj F).map (sq.cone.app x) = eqToHom h ≫ x.fiber.down.as :=
  ⟨_, sq.base x⟩

attribute [local irreducible] sliceExtension sliceExtensionTotalComparison

/-- The square of a torsor over the marked neutral section, written on the classifying stack: its
cell, its cone, and the universal arrow from the trivial torsor. -/
theorem exists_markedTorsorSquare {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (B : Over S) (y : QuotientStackObj G.X (Over.mk (𝟙 S)) B) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let L := trivialTorsorFunctor G
    let D := quotientStackOver G.X (Over.mk (𝟙 S))
    let J : D.X.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck :=
      sliceExtensionTotalComparison H
    let π : (schemeStack y.E.left).toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor :=
      schemeStackMap y.π.left
    let U : (schemeStack y.E.left).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
      schemeStackMap y.E.hom
    ∀ (t : (schemeStack S).toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)
      (et : map t ⋙ J ≅ schemeStackTotalFunctor S ⋙ L)
      (_ : ∀ x, ∃ h, (totalProj H).map (et.hom.app x) = eqToHom h)
      (c : (schemeStack B.left).toSchPseudofunctor ⟶ D.X.toSchPseudofunctor)
      (_ : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅ torsorPoint G B y)),
    ∃ (ε : L.obj y.E ⟶ (⟨B, y⟩ : H.CoGrothendieck))
      (b : map c ⋙ J ⟶ (Functor.const _).obj (⟨B, y⟩ : H.CoGrothendieck))
      (η : U ≫ t ≅ π ≫ c),
      IsTwoCartesianWithCell (F := schemeStack S) (X := D.X) (F' := schemeStack y.E.left)
        (X' := schemeStack B.left) t c U π η ∧
      (trivialTorsorPointedFamily G).sec y.E ≫ ((torsorTotalSpace G).map ε).hom =
        (eqToHom (trivialTorsorFunctor_forget G)).app y.E ∧
      (∀ x, ∃ h, (totalProj H).map (b.app x) = eqToHom h ≫ x.fiber.down.as) ∧
      ∀ x, ∃ g : (schemeStackTotalFunctor S).obj ((map U).obj x) ⟶ y.E,
        (∃ h, g.left = eqToHom h ≫ x.fiber.down.as) ∧
        J.map (coGrothendieckCellComponent η x) ≫ b.app ((map π).obj x) =
          et.hom.app ((map U).obj x) ≫ L.map g ≫ ε := by
  intro H L D J π U t et het c hc
  obtain ⟨i⟩ := hc
  obtain ⟨ε, hε, hf, hst, ⟨sq⟩⟩ := markedTorsorProjectionSquare G t et het ⟨B, y⟩ c
    (i ≪≫ eqToIso (torsorPoint_eq G B y))
  refine ⟨ε, sq.cone, sq.cell, sq.cartesian, hε, sq.map_cone, fun x => ?_⟩
  obtain ⟨g, hg, h⟩ := sq.test x
  exact ⟨g, hg, (congrArg (fun a => J.map a ≫ sq.cone.app ((map π).obj x))
    (coGrothendieckCellComponent_eq sq.cell x)).trans h⟩

end HodgeAtoms.Stack

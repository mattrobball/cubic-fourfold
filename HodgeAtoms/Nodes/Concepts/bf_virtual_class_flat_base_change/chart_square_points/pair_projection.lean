module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency false in
/-- Project a map between points of the pullback of two lifts to the first factors. -/
theorem exists_project_chartPair_arrow {X Y B C D U : SchPseudofunctor.{0}}
    (p : X ⟶ B) (i : C ⟶ B) (g : Y ⟶ X) (p' : Y ⟶ C) (e : g ≫ p ≅ p' ≫ i)
    (u : D ⟶ U) (s : U ⟶ X) (t : D ⟶ C) (ψ : (u ≫ s) ≫ p ≅ t ≫ i) :
    let L := twoFiberProduct.lift.{1, 0} p i g p' e
    let A := twoFiberProduct.lift.{1, 0} p i (u ≫ s) t ψ
    let project := fun (z : (twoFiberProduct.{1, 0} L A).CoGrothendieck) =>
      (⟨z.base, ⟨z.fiber.fst, (u.app ⟨op z.base⟩).toFunctor.obj z.fiber.snd,
        ((twoFiberProduct.fst.{1, 0} p i).app ⟨op z.base⟩).toFunctor.mapIso z.fiber.iso⟩⟩ :
          (twoFiberProduct.{1, 0} g s).CoGrothendieck)
    ∀ {z z' : (twoFiberProduct.{1, 0} L A).CoGrothendieck} (m : z ⟶ z'),
      ∃ n : project z ⟶ project z', n.base = m.base := by
  intro L A project z z' m
  let F := twoFiberProduct.fst.{1, 0} L A
  let G := twoFiberProduct.snd.{1, 0} L A
  let P := twoFiberProduct.fst.{1, 0} p i
  let d : F ≫ g ≅ (G ≫ u) ≫ s :=
    whiskerLeftIso F (twoFiberProduct.liftCompFst.{1, 0} p i g p' e).symm ≪≫
      (α_ F L P).symm ≪≫
      whiskerRightIso (twoFiberProduct.iso.{1, 0} L A) P ≪≫
      α_ G A P ≪≫
      whiskerLeftIso G (twoFiberProduct.liftCompFst.{1, 0} p i (u ≫ s) t ψ) ≪≫
      (α_ G u s).symm
  let J := twoFiberProduct.lift.{1, 0} g s F (G ≫ u) d
  have eq : ∀ y : (twoFiberProduct.{1, 0} L A).CoGrothendieck,
      (J.app ⟨op y.base⟩).toFunctor.obj y.fiber = (project y).fiber := by
    intro y
    have hd : twoFiberProduct.liftIso.{1, 0} g s F (G ≫ u) d ⟨op y.base⟩ y.fiber =
        (P.app ⟨op y.base⟩).toFunctor.mapIso y.fiber.iso := by
      apply Iso.ext
      change 𝟙 _ ≫ 𝟙 _ ≫ (P.app ⟨op y.base⟩).toFunctor.map y.fiber.iso.hom ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp
    exact congrArg (fun a => (⟨y.fiber.fst, (u.app ⟨op y.base⟩).toFunctor.obj y.fiber.snd, a⟩ :
      (twoFiberProduct.{1, 0} g s).obj ⟨op y.base⟩)) hd
  let n := (Pseudofunctor.CoGrothendieck.map J).map m
  exact ⟨⟨m.base, eqToHom (eq z).symm ≫ n.fiber ≫
    ((twoFiberProduct.{1, 0} g s).map m.base.op.toLoc).toFunctor.map (eqToHom (eq z'))⟩, rfl⟩

end HodgeAtoms.Stack


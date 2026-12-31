module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_on_test

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The torsor transition between two identical lifts is the unit. -/
theorem fppfCechTranslation_unit {S : Scheme.{u}} {G E B : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left)) :
    let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap π.left)) Z :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap π.left)
    ∀ (U : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (twoFibreProductStack p p).toSchPseudofunctor.obj U),
      x.fst.snd.down.as = x.snd.snd.down.as →
      (((fppfTorsorCechTranslation (G := G) π z).app U).toFunctor.obj x).down.as ≫
        (fst G E).left = (x.fst.snd.down.as ≫ E.hom) ≫ η[G].left := by
  intro p U x h
  let V := Over.mk (x.fst.snd.down.as ≫ E.hom)
  let s : V ⟶ E := Over.homMk x.fst.snd.down.as rfl
  have e := fppfTorsorCechTranslationOnTest (G := G) π z U x V (𝟙 _) s s 1
    (Category.id_comp _).symm (h.trans (Category.id_comp _).symm) (one_smul _ _)
  rw [Category.id_comp] at e
  exact e.symm

end HodgeAtoms.Stack

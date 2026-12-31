module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Subobject.MonoOver

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Translating carries the first lift to the second lift, and these two
values characterize the result at every test point. -/
@[blueprint "fppf_torsor_cech_translation_laws"]
theorem fppfTorsorCechTranslationLaws {S : Scheme.{u}} {G E B : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [h : IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left)) :
    let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap π.left)) Z :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap π.left)
    ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (twoFibreProductStack p p).toSchPseudofunctor.obj V),
      let t := (((fppfTorsorCechTranslation (G := G) π z).app V).toFunctor.obj x).down.as
      t ≫ γ[G, E].left = x.snd.snd.down.as ∧ t ≫ (snd G E).left = x.fst.snd.down.as ∧
        ∀ y : V.as.unop ⟶ (G ⊗ E).left,
          y ≫ γ[G, E].left = x.snd.snd.down.as → y ≫ (snd G E).left = x.fst.snd.down.as → y = t := by
  intro p V x t
  let σ := fppfTorsorMap π h.actOver
  let m := (((stackSchemeCoverOverlapPair z π.left).app V).toFunctor.obj x).down.as
  have recover : t ≫ σ = m := by
    change (m ≫ inv σ) ≫ σ = m
    simp
  have left (a : V.as.unop ⟶ (G ⊗ E).left) :
      (a ≫ σ) ≫ pullback.fst π.left π.left = a ≫ γ[G, E].left := by
    exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (pullback.lift_fst _ _ _))
  have right (a : V.as.unop ⟶ (G ⊗ E).left) :
      (a ≫ σ) ≫ pullback.snd π.left π.left = a ≫ (snd G E).left := by
    exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (pullback.lift_snd _ _ _))
  have hm₁ : m ≫ pullback.fst π.left π.left = x.snd.snd.down.as := pullback.lift_fst _ _ _
  have hm₀ : m ≫ pullback.snd π.left π.left = x.fst.snd.down.as := pullback.lift_snd _ _ _
  refine ⟨(left t).symm.trans ((congrArg (· ≫ pullback.fst π.left π.left) recover).trans hm₁),
    (right t).symm.trans ((congrArg (· ≫ pullback.snd π.left π.left) recover).trans hm₀), ?_⟩
  intro y hy₁ hy₀
  apply (cancel_mono σ).1
  rw [recover]
  exact pullback.hom_ext ((left y).trans (hy₁.trans hm₁.symm))
    ((right y).trans (hy₀.trans hm₀.symm))

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws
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

/-- On a marked test, even after arbitrary restriction of that test, the
group coordinate of the Čech map is characterized by the action on the two points. -/
@[blueprint "fppf_torsor_cech_translation_on_test"]
theorem fppfTorsorCechTranslationOnTest {S : Scheme.{u}} {G E B : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [h : IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left)) :
    let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap π.left)) Z :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap π.left)
    ∀ (U : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (twoFibreProductStack p p).toSchPseudofunctor.obj U)
      (V : Over S) (v : V.left ⟶ U.as.unop) (s₀ s₁ : V ⟶ E) (g : V ⟶ G),
      s₀.left = v ≫ x.fst.snd.down.as → s₁.left = v ≫ x.snd.snd.down.as → g • s₀ = s₁ →
      g.left = v ≫ (((fppfTorsorCechTranslation (G := G) π z).app U).toFunctor.obj x).down.as ≫
        (fst G E).left := by
  intro p U x V v s₀ s₁ g h₀ h₁ hg
  let t := (((fppfTorsorCechTranslation (G := G) π z).app U).toFunctor.obj x).down.as
  let σ := fppfTorsorMap π h.actOver
  have ht := fppfTorsorCechTranslationLaws (G := G) π z U x
  have ht₁ : t ≫ γ[G, E].left = x.snd.snd.down.as := ht.1
  have ht₀ : t ≫ (snd G E).left = x.fst.snd.down.as := ht.2.1
  have hx : (lift g s₀).left ≫ γ[G, E].left = s₁.left := congrArg Over.Hom.left hg
  have hy : (lift g s₀).left ≫ (snd G E).left = s₀.left := congrArg Over.Hom.left (lift_snd g s₀)
  have hfst : σ ≫ pullback.fst π.left π.left = γ[G, E].left := pullback.lift_fst _ _ _
  have hsnd : σ ≫ pullback.snd π.left π.left = (snd G E).left := pullback.lift_snd _ _ _
  have he : (lift g s₀).left = v ≫ t := by
    apply (cancel_mono σ).1
    apply pullback.hom_ext
    · simpa only [Category.assoc, hfst, hx, ht₁] using h₁
    · simpa only [Category.assoc, hsnd, hy, ht₀] using h₀
  calc
    g.left = (lift g s₀).left ≫ (fst G E).left := (congrArg Over.Hom.left (lift_fst g s₀)).symm
    _ = _ := by rw [he, Category.assoc]

end HodgeAtoms.Stack

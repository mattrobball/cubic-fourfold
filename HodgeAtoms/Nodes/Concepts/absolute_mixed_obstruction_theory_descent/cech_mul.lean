module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_on_test
import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The three group coordinates of a composable Čech triangle are the
second projection, first projection and multiplication of one point of
the group square, in that order. -/
theorem fppfCechTranslation_mul {S : Scheme.{u}} {G E B : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left)) :
    let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap π.left)) Z :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap π.left)
    ∀ (U : LocallyDiscrete Scheme.{u}ᵒᵖ),
    let R := (twoFibreProductStack p p).toSchPseudofunctor.obj U
    let t := fun x : R => (((fppfTorsorCechTranslation (G := G) π z).app U).toFunctor.obj x).down.as
    ∀ i j k : R,
      i.fst.snd.down.as = k.fst.snd.down.as →
      i.snd.snd.down.as = j.fst.snd.down.as →
      j.snd.snd.down.as = k.snd.snd.down.as →
      ∃ m : U.as.unop ⟶ (G ⊗ G).left,
        m ≫ (fst G G).left = t j ≫ (fst G E).left ∧
        m ≫ (snd G G).left = t i ≫ (fst G E).left ∧
        m ≫ μ[G].left = t k ≫ (fst G E).left := by
  intro p U R t i j k h₀ h₁ h₂
  have law := fppfTorsorCechTranslationLaws (G := G) π z U
  let V := Over.mk (t i ≫ (G ⊗ E).hom)
  let a : V ⟶ G ⊗ E := Over.homMk (t i) rfl
  have hj : t j ≫ (G ⊗ E).hom = V.hom := by
    change t j ≫ (G ⊗ E).hom = t i ≫ (G ⊗ E).hom
    calc
      _ = (t j ≫ (snd G E).left) ≫ E.hom := by rw [Category.assoc, Over.w]
      _ = (t i ≫ γ[G, E].left) ≫ E.hom := by rw [(law j).2.1, (law i).1, h₁]
      _ = _ := by
        rw [Category.assoc, Over.w]
        rfl
  let b : V ⟶ G ⊗ E := Over.homMk (t j) hj
  let g := b ≫ fst G E
  let h := a ≫ fst G E
  refine ⟨(lift g h).left, congrArg Over.Hom.left (lift_fst g h),
    congrArg Over.Hom.left (lift_snd g h), ?_⟩
  have act (w : V ⟶ G ⊗ E) : (w ≫ fst G E) • (w ≫ snd G E) = w ≫ γ[G, E] := by
    rw [Hom.smul_def, ← comp_lift_assoc]
    simp
  have mid : a ≫ γ[G, E] = b ≫ snd G E := by
    apply Over.OverMorphism.ext
    exact (law i).1.trans (h₁.trans (law j).2.1.symm)
  have hm : (g * h) • (a ≫ snd G E) = b ≫ γ[G, E] := by
    rw [mul_smul, show h • (a ≫ snd G E) = _ from act a, mid]
    exact act b
  have eq := fppfTorsorCechTranslationOnTest (G := G) π z U k V (𝟙 _) _ _ _
    ((law i).2.1.trans (h₀.trans (Category.id_comp _).symm))
    ((law j).1.trans (h₂.trans (Category.id_comp _).symm)) hm
  rw [Category.id_comp] at eq
  exact eq

end HodgeAtoms.Stack

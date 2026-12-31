module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Tactic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic

/-!
Lean realization of the existing coherent-linearization definition owner. No
existence theorem is asserted; the native sheaf E is an explicit input.
All notation below expands native expressions; it declares no carrier or map aliases.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Data of the existing coherent-linearization concept on the given native
sheaf E for the native group action: its action/projection pullback
isomorphism, coherence, and explicit unit and cocycle equations. Pullback
rebracketing is coherent by
`Scheme.Modules.pseudofunctor_associativity`.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf", ext]
structure CoherentLinearizationGeneral
    {S : Scheme} {G : Over S} [CategoryTheory.GrpObj G]
    {X : Scheme} (p : X ⟶ S)
    [ModObj G (Over.mk p)] (E : X.Modules) : Type where
  /-- The isomorphism from action pullback to projection pullback. -/
  pullbackIso :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E
  /-- The underlying sheaf is coherent. -/
  isCoherent : SheafOfModules.IsCoherent E
  /-- The isomorphism restricts to the identity along the unit section. -/
  unit :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let u := (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p)))
    let hua : u ≫ a = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    let huq : u ≫ q = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        snd G (Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    (Scheme.Modules.pullbackId X).inv.app E ≫
      (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp u a).inv.app E ≫
      (Scheme.Modules.pullback u).map pullbackIso.hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app E ≫
      (Scheme.Modules.pullbackCongr huq).hom.app E ≫
      (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E
  /-- Pulling back along multiplication agrees with two successive actions. -/
  cocycle :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk p))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
    let hma : m ≫ a = b ≫ a := by
      change ((μ[G] ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p)).left =
        (((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left
      rw [ModObj.mul_smul_self, Category.assoc]
    let hbq : b ≫ q = r ≫ a := by
      change (((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) ≫
        snd G (Over.mk p)).left =
        (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left
      simp only [Category.assoc, whiskerLeft_snd]
    let hmq : m ≫ q = r ≫ q := by
      change ((μ[G] ▷ Over.mk p) ≫ snd G (Over.mk p)).left =
        (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)) ≫ snd G (Over.mk p)).left
      simp only [Category.assoc, whiskerRight_snd, associator_hom_snd_snd]
    (Scheme.Modules.pullbackComp m a).inv.app E ≫
      (Scheme.Modules.pullback m).map pullbackIso.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app E =
    (Scheme.Modules.pullbackCongr hma).hom.app E ≫
      (Scheme.Modules.pullbackComp b a).inv.app E ≫
      (Scheme.Modules.pullback b).map pullbackIso.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
      (Scheme.Modules.pullbackComp r a).inv.app E ≫
      (Scheme.Modules.pullback r).map pullbackIso.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app E

end HodgeAtoms


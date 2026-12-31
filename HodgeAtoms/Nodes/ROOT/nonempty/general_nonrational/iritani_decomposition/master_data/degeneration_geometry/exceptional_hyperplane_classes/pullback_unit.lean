module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_linearization_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_unit_square

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms


private theorem pullbackUnitHJ
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)]
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j)
    (hjF : Gj ≫ (fst G (Over.mk p)).left =
      (fst G (Over.mk pY)).left) :
    ((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)).left ≫ Gj =
      j ≫ ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)).left := by
  have hGj : Gj ≫ (G ⊗ Over.mk p).hom = (G ⊗ Over.mk pY).hom := by
    calc Gj ≫ (G ⊗ Over.mk p).hom
        = Gj ≫ ((snd G (Over.mk p)).left ≫ p) :=
          congrArg (Gj ≫ ·) (Over.w (snd G (Over.mk p))).symm
      _ = (Gj ≫ (snd G (Over.mk p)).left) ≫ p :=
          (Category.assoc Gj (snd G (Over.mk p)).left p).symm
      _ = ((snd G (Over.mk pY)).left ≫ j) ≫ p := by rw [hjQ]
      _ = (snd G (Over.mk pY)).left ≫ pY := by
          rw [Category.assoc]; exact congrArg ((snd G (Over.mk pY)).left ≫ ·) hj
      _ = (G ⊗ Over.mk pY).hom := Over.w (snd G (Over.mk pY))
  set GjOver : G ⊗ Over.mk pY ⟶ G ⊗ Over.mk p := Over.homMk Gj hGj with hGjOverdef
  have hjFover : GjOver ≫ fst G (Over.mk p) = fst G (Over.mk pY) := by
    apply CommaMorphism.ext
    · simp only [Over.comp_left, hGjOverdef, Over.homMk_left]
      exact hjF
    · rfl
  have hjQover : GjOver ≫ snd G (Over.mk p) =
      snd G (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p) := by
    apply CommaMorphism.ext
    · simp only [Over.comp_left, hGjOverdef, Over.homMk_left]
      exact hjQ
    · rfl
  have hjUover : ((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)) ≫ GjOver =
      (Over.homMk j hj : Over.mk pY ⟶ Over.mk p) ≫
        ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, hjFover]
    · simp [Category.assoc, hjQover]
  have h := congrArg CommaMorphism.left hjUover
  simpa only [Over.comp_left, hGjOverdef, Over.homMk_left] using h

theorem pullbackUnitEq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (E : X.Modules)
    (lin : CoherentLinearizationGeneral (G := G) p E)
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjA : (ModObj.smul (M := G) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j)
    (φ : (pullback (ModObj.smul (M := G) (X := Over.mk pY)).left).obj
      ((pullback j).obj E) ⟶ (pullback (snd G (Over.mk pY)).left).obj
        ((pullback j).obj E))
    (hφ : φ =
      (pullbackComp (ModObj.smul (M := G) (X := Over.mk pY)).left j).hom.app E ≫
      (pullbackCongr hjA).hom.app E ≫
      (pullbackComp Gj (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app E ≫
      (pullback Gj).map lin.pullbackIso.hom ≫
      (pullbackComp Gj (snd G (Over.mk p)).left).hom.app E ≫
      (pullbackCongr hjQ).hom.app E ≫
      (pullbackComp (snd G (Over.mk pY)).left j).inv.app E)
    (hjF : Gj ≫ (fst G (Over.mk p)).left =
      (fst G (Over.mk pY)).left) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY))
    let q := (Over.forget S).map (snd G (Over.mk pY))
    let u := (Over.forget S).map ((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ (Over.mk pY)))
    let hua : u ≫ a = 𝟙 Y := by
      change ((((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)) ≫
          ModObj.smul (M := G) (X := Over.mk pY)).left) = 𝟙 Y
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    let huq : u ≫ q = 𝟙 Y := by
      change ((((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)) ≫
        snd G (Over.mk pY)).left) = 𝟙 Y
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    (pullbackId Y).inv.app ((pullback j).obj E) ≫
      (pullbackCongr hua.symm).hom.app ((pullback j).obj E) ≫
      (pullbackComp u a).inv.app ((pullback j).obj E) ≫
      (pullback u).map φ ≫
      (pullbackComp u q).hom.app ((pullback j).obj E) ≫
      (pullbackCongr huq).hom.app ((pullback j).obj E) ≫
      (pullbackId Y).hom.app ((pullback j).obj E) = 𝟙 ((pullback j).obj E) := by
  let aX : (G ⊗ Over.mk p).left ⟶ X := (ModObj.smul (M := G) (X := Over.mk p)).left
  let qX : (G ⊗ Over.mk p).left ⟶ X := (snd G (Over.mk p)).left
  let uX : X ⟶ (G ⊗ Over.mk p).left :=
    ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)).left
  have huaX : uX ≫ aX = 𝟙 X := by
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
      ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huqX : uX ≫ qX = 𝟙 X := by
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
      snd G (Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  let aY : (G ⊗ Over.mk pY).left ⟶ Y := (ModObj.smul (M := G) (X := Over.mk pY)).left
  let qY : (G ⊗ Over.mk pY).left ⟶ Y := (snd G (Over.mk pY)).left
  let uY : Y ⟶ (G ⊗ Over.mk pY).left :=
    ((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)).left
  have huaY : uY ≫ aY = 𝟙 Y := by
    change ((((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)) ≫
      ModObj.smul (M := G) (X := Over.mk pY)).left) = 𝟙 Y
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huqY : uY ≫ qY = 𝟙 Y := by
    change ((((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY)) ≫
      snd G (Over.mk pY)).left) = 𝟙 Y
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have sa : CommSq (uY ≫ aY) j j (uX ≫ aX) :=
    ⟨by rw [huaY, huaX, Category.id_comp, Category.comp_id]⟩
  have sq : CommSq (uY ≫ qY) j j (uX ≫ qX) :=
    ⟨by rw [huqY, huqX, Category.id_comp, Category.comp_id]⟩
  have hs := pullbackLinearizationLeg p pY E lin j hj Gj hjA hjQ φ hφ j uY uX
    (pullbackUnitHJ p pY j hj Gj hjQ hjF) sa sq
  have hu : (pullbackId X).inv.app E ≫ (pullbackCongr huaX.symm).hom.app E ≫
      ((pullbackComp uX aX).inv.app E ≫
        (pullback uX).map lin.pullbackIso.hom ≫
        (pullbackComp uX qX).hom.app E) ≫
      (pullbackCongr huqX).hom.app E ≫ (pullbackId X).hom.app E = 𝟙 E := by
    simp only [Category.assoc]
    exact lin.unit
  have result := pullbackUnitSquare j E (uX ≫ aX) (uX ≫ qX) (uY ≫ aY) (uY ≫ qY)
    huaX huqX huaY huqY sa sq _ _ hs hu
  simp only [Category.assoc] at result
  exact result

end HodgeAtoms

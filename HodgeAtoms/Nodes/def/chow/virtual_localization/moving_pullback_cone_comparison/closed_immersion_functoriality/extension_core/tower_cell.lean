module
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The two maps to the centre are isomorphic, compatibly with the deformation
and zero-fibre comparison cells, when the ambient map preserves the centre. -/
theorem coneSpecialization_towerCell
    {W Z Z₁ Dtot Dtot₁ D0 D0₁ : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {w₁ : StackInGroupoids.Hom W Z₁}
    (hw : IsClosedImmersion w)
    {p : StackInGroupoids.Hom Z₁ Z} (h : w₁.vcomp p = w)
    {pr : StackInGroupoids.Hom Dtot Z} {pr₁ : StackInGroupoids.Hom Dtot₁ Z₁}
    {inc : StackInGroupoids.Hom D0 Dtot} {inc₁ : StackInGroupoids.Hom D0₁ Dtot₁}
    {zp : StackInGroupoids.Hom D0 W} {zp₁ : StackInGroupoids.Hom D0₁ W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp pr))
    (hcomm₁ : @Iso (D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from zp₁.vcomp w₁)
      (show D0₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor from inc₁.vcomp pr₁))
    {m : StackInGroupoids.Hom Dtot₁ Dtot} {c : StackInGroupoids.Hom D0₁ D0}
    {μ : @Iso (Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from m.vcomp pr)
      (show Dtot₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from pr₁.vcomp p)}
    {η : @Iso (D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from c.vcomp inc)
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from inc₁.vcomp m)} :
    ∃ κ : @Iso (D0₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (c.vcomp zp) zp₁,
      ∀ y : D0₁.toSchPseudofunctor.CoGrothendieck,
        (map w).map ((coGrothendieckMapIso κ).hom.app y) ≫
          eqToHom (CategoryTheory.Functor.congr_obj
            ((congrArg map h.symm).trans (map_comp_eq w₁ p)) ((map zp₁).obj y)) ≫
          (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso hcomm₁).hom.app y) =
        (coGrothendieckMapIso hcomm).hom.app ((Pseudofunctor.CoGrothendieck.map c).obj y) ≫
          (Pseudofunctor.CoGrothendieck.map pr).map ((coGrothendieckMapIso η).hom.app y) ≫
          (coGrothendieckMapIso μ).hom.app ((Pseudofunctor.CoGrothendieck.map inc₁).obj y) := by
  subst w
  let w := w₁.vcomp p
  let cL : D0₁.toSchPseudofunctor ⟶ D0.toSchPseudofunctor := c
  let r : D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor := zp
  let r₁ : D0₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor := zp₁
  let ι₀ : D0.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor := inc
  let ι₁ : D0₁.toSchPseudofunctor ⟶ Dtot₁.toSchPseudofunctor := inc₁
  let mL : Dtot₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor := m
  let P : Dtot.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := pr
  let P₁ : Dtot₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor := pr₁
  let pL : Z₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := p
  let wL : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := w
  let w₁L : W.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor := w₁
  let ρ : (cL ≫ r) ≫ wL ≅ r₁ ≫ wL :=
    α_ cL r wL ≪≫ Bicategory.whiskerLeftIso cL hcomm ≪≫ (α_ cL ι₀ P).symm ≪≫
      Bicategory.whiskerRightIso η P ≪≫ α_ ι₁ mL P ≪≫ Bicategory.whiskerLeftIso ι₁ μ ≪≫
      (α_ ι₁ P₁ pL).symm ≪≫ Bicategory.whiskerRightIso hcomm₁.symm pL ≪≫ α_ r₁ w₁L pL
  obtain ⟨κ, hκ⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF wL
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful w hw S.as.unop).symm) ρ
  have hκ_pt : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : D0₁.toSchPseudofunctor.obj V),
      (wL.app V).toFunctor.map (cellAt κ.hom V x) ≫
        (pL.app V).toFunctor.map (cellAt hcomm₁.hom V x) =
      cellAt hcomm.hom V ((cL.app V).toFunctor.obj x) ≫
        (P.app V).toFunctor.map (cellAt η.hom V x) ≫
        cellAt μ.hom V ((ι₁.app V).toFunctor.obj x) := by
    intro V x
    have := Z.isGroupoid V.as.unop
    have h1 := congrArg (fun m' => cellAt m' V x) hκ
    change (wL.app V).toFunctor.map (cellAt κ.hom V x) =
      𝟙 _ ≫ cellAt hcomm.hom V ((cL.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (P.app V).toFunctor.map (cellAt η.hom V x) ≫ 𝟙 _ ≫
        cellAt μ.hom V ((ι₁.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (pL.app V).toFunctor.map (cellAt hcomm₁.inv V x) ≫ 𝟙 _ at h1
    simp only [Category.id_comp, Category.comp_id] at h1
    rw [h1]
    have hhc_inv : (pL.app V).toFunctor.map (cellAt hcomm₁.inv V x) ≫
        (pL.app V).toFunctor.map (cellAt hcomm₁.hom V x) = 𝟙 _ := by
      rw [← Functor.map_comp]
      have h : cellAt hcomm₁.inv V x ≫ cellAt hcomm₁.hom V x = 𝟙 _ :=
        congrArg (fun m' => cellAt m' V x) hcomm₁.inv_hom_id
      rw [h, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, hhc_inv]
    erw [Category.comp_id]
  refine ⟨κ, fun y => ?_⟩
  have e : eqToHom (CategoryTheory.Functor.congr_obj
      ((congrArg map (rfl : w = w)).trans (map_comp_eq w₁ p)) ((map zp₁).obj y)) =
      𝟙 ((map w).obj ((map zp₁).obj y)) := rfl
  rw [e]
  erw [Category.id_comp]
  rcases y with ⟨T, x⟩
  have h1 := congrArg (ι Z.toSchPseudofunctor T).map (hκ_pt ⟨op T⟩ x)
  simp only [Functor.map_comp] at h1
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  exact h1

end HodgeAtoms.Stack

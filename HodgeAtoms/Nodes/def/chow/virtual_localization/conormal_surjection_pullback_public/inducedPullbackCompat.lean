module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.virtual_pullback_flat_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.chart_cover_and_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.is_induced_by.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

private noncomputable def inducedPullbackCompat_theta
    {C₁X CX WX W₁X N_tot N₁_tot : StackInGroupoids.{u}}
    {cL : StackInGroupoids.Hom C₁X CX} {qL : StackInGroupoids.Hom W₁X WX}
    {zp : StackInGroupoids.Hom CX WX} {zp₁ : StackInGroupoids.Hom C₁X W₁X}
    (κ : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (cL.vcomp zp) (zp₁.vcomp qL))
    {u' : StackInGroupoids.Hom N₁_tot N_tot}
    {pN : StackInGroupoids.Hom N_tot WX} {pN₁ : StackInGroupoids.Hom N₁_tot W₁X}
    (hu'_proj : u'.vcomp pN = pN₁.vcomp qL)
    {e : StackInGroupoids.Hom CX N_tot} {e₁ : StackInGroupoids.Hom C₁X N₁_tot}
    (χ' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp pN) zp)
    (χ₁' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e₁.vcomp pN₁) zp₁) :
    @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((cL.vcomp e).vcomp pN) ((e₁.vcomp u').vcomp pN) :=
  let t1 : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((cL.vcomp e).vcomp pN) (cL.vcomp (e.vcomp pN)) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc cL e pN)
  let t2 : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (cL.vcomp (e.vcomp pN)) (cL.vcomp zp) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ C₁X.toSchPseudofunctor CX.toSchPseudofunctor
      WX.toSchPseudofunctor cL _ _ χ'
  let t3 : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (zp₁.vcomp qL) ((e₁.vcomp pN₁).vcomp qL) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ C₁X.toSchPseudofunctor W₁X.toSchPseudofunctor
      WX.toSchPseudofunctor _ _ χ₁'.symm qL
  let t4 : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((e₁.vcomp pN₁).vcomp qL) (e₁.vcomp (pN₁.vcomp qL)) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc e₁ pN₁ qL)
  let t5 : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (e₁.vcomp (pN₁.vcomp qL)) (e₁.vcomp (u'.vcomp pN)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ C₁X.toSchPseudofunctor
      N₁_tot.toSchPseudofunctor WX.toSchPseudofunctor e₁ _ _
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu'_proj.symm)
  let t6 : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (e₁.vcomp (u'.vcomp pN)) ((e₁.vcomp u').vcomp pN) :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (strongTrans_vcomp_assoc e₁ u' pN).symm
  t1 ≪≫ t2 ≪≫ κ ≪≫ t3 ≪≫ t4 ≪≫ t5 ≪≫ t6

private lemma inducedPullbackCompat_theta_app
    {C₁X CX WX W₁X N_tot N₁_tot : StackInGroupoids.{u}}
    {cL : StackInGroupoids.Hom C₁X CX} {qL : StackInGroupoids.Hom W₁X WX}
    {zp : StackInGroupoids.Hom CX WX} {zp₁ : StackInGroupoids.Hom C₁X W₁X}
    (κ : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (cL.vcomp zp) (zp₁.vcomp qL))
    {u' : StackInGroupoids.Hom N₁_tot N_tot}
    {pN : StackInGroupoids.Hom N_tot WX} {pN₁ : StackInGroupoids.Hom N₁_tot W₁X}
    (hu'_proj : u'.vcomp pN = pN₁.vcomp qL)
    {e : StackInGroupoids.Hom CX N_tot} {e₁ : StackInGroupoids.Hom C₁X N₁_tot}
    (χ' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp pN) zp)
    (χ₁' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e₁.vcomp pN₁) zp₁)
    (y : C₁X.toSchPseudofunctor.CoGrothendieck)
    (h : (Pseudofunctor.CoGrothendieck.map pN).obj
        ((Pseudofunctor.CoGrothendieck.map u').obj
          ((Pseudofunctor.CoGrothendieck.map e₁).obj y)) =
      (Pseudofunctor.CoGrothendieck.map qL).obj
        ((Pseudofunctor.CoGrothendieck.map pN₁).obj
          ((Pseudofunctor.CoGrothendieck.map e₁).obj y))) :
    (coGrothendieckMapIso (inducedPullbackCompat_theta κ hu'_proj χ' χ₁')).hom.app y ≫ eqToHom h =
      (coGrothendieckMapIso χ').hom.app ((Pseudofunctor.CoGrothendieck.map cL).obj y) ≫
        (coGrothendieckMapIso κ).hom.app y ≫
        (Pseudofunctor.CoGrothendieck.map qL).map ((coGrothendieckMapIso χ₁').inv.app y) := by
  have hMapIso_trans : ∀ {A' B' : StackInGroupoids.{u}}
      {f₁ f₂ f₃ : StackInGroupoids.Hom A' B'}
      (e1 : @Iso (A'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory f₁ f₂)
      (e2 : @Iso (A'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory f₂ f₃)
      (x : A'.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso (e1 ≪≫ e2)).hom.app x =
        (coGrothendieckMapIso e1).hom.app x ≫ (coGrothendieckMapIso e2).hom.app x := by
    intro A' B' f₁ f₂ f₃ e1 e2 x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Cat.Hom.toNatTrans_comp]
    simp only [CategoryTheory.NatTrans.comp_app]
    rw [Functor.map_comp]
  have hMapIso_eqToIso : ∀ {F' G' : SchPseudofunctor.{u}}
      {f₁ f₂ : Pseudofunctor.StrongTrans F' G'} (he : f₁ = f₂) (x : Pseudofunctor.CoGrothendieck F'),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f₁ f₂ he)).hom.app x =
        eqToHom (congrArg (fun k' => (Pseudofunctor.CoGrothendieck.map k').obj x) he) := by
    intro F' G' f₁ f₂ he x
    subst he
    change (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f₁ f₁ rfl)).hom.app x =
      eqToHom (rfl : (Pseudofunctor.CoGrothendieck.map f₁).obj x =
        (Pseudofunctor.CoGrothendieck.map f₁).obj x)
    rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
    simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.id_app]
    exact (Pseudofunctor.CoGrothendieck.ι G' x.base).map_id _
  dsimp only [inducedPullbackCompat_theta]
  simp only [hMapIso_trans, Category.assoc]
  have ht1 : (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc cL e pN))).hom.app y = 𝟙 _ := by
    rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  have ht2 : (coGrothendieckMapIso
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₁X.toSchPseudofunctor CX.toSchPseudofunctor
        WX.toSchPseudofunctor cL _ _ χ')).hom.app y =
      (coGrothendieckMapIso χ').hom.app ((Pseudofunctor.CoGrothendieck.map cL).obj y) := by
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      CategoryTheory.Cat.whiskerLeft_app]
    rfl
  have ht3 : (coGrothendieckMapIso
      (@Bicategory.whiskerRightIso SchPseudofunctor _ C₁X.toSchPseudofunctor W₁X.toSchPseudofunctor
        WX.toSchPseudofunctor _ _ χ₁'.symm qL)).hom.app y =
      (Pseudofunctor.CoGrothendieck.map qL).map ((coGrothendieckMapIso χ₁').inv.app y) := by
    have hinv : (coGrothendieckMapIso χ₁'.symm).hom.app y =
        (coGrothendieckMapIso χ₁').inv.app y := by
      have hc' : (coGrothendieckMapIso χ₁').hom.app y ≫
          (coGrothendieckMapIso χ₁'.symm).hom.app y = 𝟙 _ := by
        rw [← hMapIso_trans χ₁' χ₁'.symm y]
        have he : χ₁' ≪≫ χ₁'.symm = @Iso.refl (C₁X.toSchPseudofunctor ⟶ W₁X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory _ := by
          apply @CategoryTheory.Iso.ext (C₁X.toSchPseudofunctor ⟶ W₁X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory _ _ _ _
          simp
        rw [he, coGrothendieckMapIso_hom_app]
        simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
          CategoryTheory.Cat.Hom₂.id_app]
        exact (Pseudofunctor.CoGrothendieck.ι W₁X.toSchPseudofunctor y.base).map_id _
      simpa using CategoryTheory.IsIso.eq_inv_of_hom_inv_id hc'
    rw [← hinv, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Cat.whiskerRight_app]
  have ht4 : (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc e₁ pN₁ qL))).hom.app y = 𝟙 _ := by
    rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  have ht5 : (coGrothendieckMapIso
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₁X.toSchPseudofunctor
        N₁_tot.toSchPseudofunctor WX.toSchPseudofunctor e₁ _ _
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu'_proj.symm))).hom.app y =
      eqToHom h.symm := by
    have hL : (coGrothendieckMapIso
        (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₁X.toSchPseudofunctor
          N₁_tot.toSchPseudofunctor WX.toSchPseudofunctor e₁ _ _
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu'_proj.symm))).hom.app y =
        (coGrothendieckMapIso
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu'_proj.symm)).hom.app
          ((Pseudofunctor.CoGrothendieck.map e₁).obj y) := by
      rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
        Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        CategoryTheory.Cat.whiskerLeft_app]
      rfl
    rw [hL, hMapIso_eqToIso]
  have ht6 : (coGrothendieckMapIso
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc e₁ u' pN).symm)).hom.app y = 𝟙 _ := by
    rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  repeat erw [Category.id_comp]
  rw [eqToHom_trans, eqToHom_refl]
  erw [Category.comp_id]

private lemma inducedPullbackCompat_theta_cell
    {C₁X CX WX W₁X N_tot N₁_tot : StackInGroupoids.{u}}
    {cL : StackInGroupoids.Hom C₁X CX} {qL : StackInGroupoids.Hom W₁X WX}
    {zp : StackInGroupoids.Hom CX WX} {zp₁ : StackInGroupoids.Hom C₁X W₁X}
    (κ : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (cL.vcomp zp) (zp₁.vcomp qL))
    {u' : StackInGroupoids.Hom N₁_tot N_tot}
    {pN : StackInGroupoids.Hom N_tot WX} {pN₁ : StackInGroupoids.Hom N₁_tot W₁X}
    (hu'_proj : u'.vcomp pN = pN₁.vcomp qL)
    {e : StackInGroupoids.Hom CX N_tot} {e₁ : StackInGroupoids.Hom C₁X N₁_tot}
    (χ' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp pN) zp)
    (χ₁' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e₁.vcomp pN₁) zp₁)
    (T : Scheme.{u}) (x : C₁X.toSchPseudofunctor.obj ⟨op T⟩) :
    cellAt (inducedPullbackCompat_theta κ hu'_proj χ' χ₁').hom ⟨op T⟩ x =
      cellAt χ'.hom ⟨op T⟩ ((cL.app ⟨op T⟩).toFunctor.obj x) ≫
        cellAt κ.hom ⟨op T⟩ x ≫
        (qL.app ⟨op T⟩).toFunctor.map (cellAt χ₁'.inv ⟨op T⟩ x) ≫
        cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (pN₁.vcomp qL) (u'.vcomp pN) hu'_proj.symm).hom ⟨op T⟩
          ((e₁.app ⟨op T⟩).toFunctor.obj x) := by
  have hcell_trans : ∀ {A' B' : StackInGroupoids.{u}} {f₁ f₂ f₃ : StackInGroupoids.Hom A' B'}
      (e1 : @Iso _ Pseudofunctor.StrongTrans.homCategory f₁ f₂)
      (e2 : @Iso _ Pseudofunctor.StrongTrans.homCategory f₂ f₃)
      (z : A'.toSchPseudofunctor.obj ⟨op T⟩),
      cellAt (e1 ≪≫ e2).hom ⟨op T⟩ z = cellAt e1.hom ⟨op T⟩ z ≫ cellAt e2.hom ⟨op T⟩ z :=
    fun _ _ _ => rfl
  have hcell_eq : ∀ {F' G' : SchPseudofunctor.{u}} {f₁ f₂ : F' ⟶ G'}
      (he : f₁ = f₂) (z : F'.obj ⟨op T⟩)
      (hz : (f₁.app ⟨op T⟩).toFunctor.obj z = (f₂.app ⟨op T⟩).toFunctor.obj z),
      cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f₁ f₂ he).hom ⟨op T⟩ z =
        eqToHom hz := fun he z hz => by subst he; simp [cellAt]
  dsimp only [inducedPullbackCompat_theta]
  simp only [hcell_trans]
  have ht1c : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (strongTrans_vcomp_assoc cL e pN)).hom ⟨op T⟩ x = 𝟙 _ :=
    (hcell_eq (strongTrans_vcomp_assoc cL e pN) x rfl).trans (eqToHom_refl _ _)
  have ht4c : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (strongTrans_vcomp_assoc e₁ pN₁ qL)).hom ⟨op T⟩ x = 𝟙 _ :=
    (hcell_eq (strongTrans_vcomp_assoc e₁ pN₁ qL) x rfl).trans (eqToHom_refl _ _)
  have ht6c : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (strongTrans_vcomp_assoc e₁ u' pN).symm).hom ⟨op T⟩ x = 𝟙 _ :=
    (hcell_eq (strongTrans_vcomp_assoc e₁ u' pN).symm x rfl).trans (eqToHom_refl _ _)
  rw [ht1c, ht4c, ht6c]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

private lemma inducedPullbackCompat_cancelCell
    {C₁X CX WX W₁X N_tot N₁_tot : StackInGroupoids.{u}}
    {cL : StackInGroupoids.Hom C₁X CX} {qL : StackInGroupoids.Hom W₁X WX}
    {zp : StackInGroupoids.Hom CX WX} {zp₁ : StackInGroupoids.Hom C₁X W₁X}
    {κ : @Iso (C₁X.toSchPseudofunctor ⟶ WX.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (cL.vcomp zp) (zp₁.vcomp qL)}
    (hκ_cart : IsTwoCartesianWithCell (F := CX) (X := WX) (F' := C₁X) (X' := W₁X) zp qL cL zp₁ κ)
    {u' : StackInGroupoids.Hom N₁_tot N_tot}
    {pN : StackInGroupoids.Hom N_tot WX} {pN₁ : StackInGroupoids.Hom N₁_tot W₁X}
    (hu'_proj : u'.vcomp pN = pN₁.vcomp qL)
    (hu'_cart : IsTwoCartesianWithCell (F := N_tot) (X := WX) (F' := N₁_tot) (X' := W₁X)
      pN qL u' pN₁ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu'_proj))
    {e : StackInGroupoids.Hom CX N_tot} {e₁ : StackInGroupoids.Hom C₁X N₁_tot}
    (χ' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp pN) zp)
    (χ₁' : @Iso _ Pseudofunctor.StrongTrans.homCategory (e₁.vcomp pN₁) zp₁)
    (γ' : @Iso _ Pseudofunctor.StrongTrans.homCategory (cL.vcomp e) (e₁.vcomp u'))
    (hγ' : ∀ (T : Scheme.{u}) (y : C₁X.toSchPseudofunctor.obj ⟨op T⟩),
      (pN.app ⟨op T⟩).toFunctor.map (cellAt γ'.hom ⟨op T⟩ y) =
        cellAt χ'.hom ⟨op T⟩ ((cL.app ⟨op T⟩).toFunctor.obj y) ≫
          cellAt κ.hom ⟨op T⟩ y ≫
          (qL.app ⟨op T⟩).toFunctor.map (cellAt χ₁'.inv ⟨op T⟩ y) ≫
          cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
            (pN₁.vcomp qL) (u'.vcomp pN) hu'_proj.symm).hom ⟨op T⟩
            ((e₁.app ⟨op T⟩).toFunctor.obj y)) :
    IsTwoCartesianWithCell (F := CX) (X := N_tot) (F' := C₁X) (X' := N₁_tot) e u' cL e₁ γ' := by
  refine withCell_cancel hu'_cart hκ_cart χ'.hom χ₁'.hom γ' fun ⟨⟨T⟩⟩ x => ?_
  rw [hγ' T x]
  have hcancel_u : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (pN₁.vcomp qL) (u'.vcomp pN) hu'_proj.symm).hom ⟨op T⟩
        ((e₁.app ⟨op T⟩).toFunctor.obj x) ≫
      cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (u'.vcomp pN) (pN₁.vcomp qL) hu'_proj).hom ⟨op T⟩
        ((e₁.app ⟨op T⟩).toFunctor.obj x) = 𝟙 _ := by
    have h : (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (pN₁.vcomp qL) (u'.vcomp pN) hu'_proj.symm).hom ≫
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (u'.vcomp pN) (pN₁.vcomp qL) hu'_proj).hom = 𝟙 _ := by
      rw [← Iso.trans_hom, eqToIso_trans, eqToIso_refl, Iso.refl_hom]
    exact congrArg (fun m' => cellAt m' ⟨op T⟩ ((e₁.app ⟨op T⟩).toFunctor.obj x)) h
  have hcancel_χ₁ : (qL.app ⟨op T⟩).toFunctor.map (cellAt χ₁'.inv ⟨op T⟩ x) ≫
      (qL.app ⟨op T⟩).toFunctor.map (cellAt χ₁'.hom ⟨op T⟩ x) = 𝟙 _ := by
    rw [← Functor.map_comp]
    have h : cellAt χ₁'.inv ⟨op T⟩ x ≫ cellAt χ₁'.hom ⟨op T⟩ x = 𝟙 _ :=
      congrArg (fun m' => cellAt m' ⟨op T⟩ x) χ₁'.inv_hom_id
    rw [h, CategoryTheory.Functor.map_id]
  simp only [Category.assoc]
  rw [← Category.assoc (cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
        (pN₁.vcomp qL) (u'.vcomp pN) hu'_proj.symm).hom ⟨op T⟩ _),
    hcancel_u, Category.id_comp, hcancel_χ₁]
  erw [Category.comp_id]

/-- The virtual pullbacks of cone embeddings induced by the same conormal surjection commute with
flat pullback along a smooth Cartesian square. -/
@[blueprint "induced_virtual_pullback_flat_pullback"]
theorem normalConeBundleVirtualPullback_flatPullback_of_isInducedBy
    {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    {hW : IsSeparatedDMFiniteType W} {hW₁ : IsSeparatedDMFiniteType W₁}
    {s : ℕ} {F₀ X₀ : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)}
    (hbase : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f pZ pW w.left cell).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (hf : IsClosedImmersion f)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    {q₀ : StackConormalSurjection f N}
    (G : NormalConeEmbeddingInBundle w hW s (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pZ cell q₀)
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : (show W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ≫
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left))
    (hsq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w.left p.left q.left w₁.left sq).app
        ⟨b⟩).toFunctor.IsEquivalence)
    (hps : IsRepresentableWith (HoldsViaSome @Smooth) p.left)
    (hZ₁ : IsSeparatedDMFiniteType Z₁)
    {pW₁ : StackInGroupoids.Hom W₁.X F₀} {pZ₁ : StackInGroupoids.Hom Z₁.X X₀}
    {cell₁ : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ₁)}
    (α : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from
        (q.left.vcomp pW)) ≅
      (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁))
    (β : (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from
        (p.left.vcomp pZ)) ≅
      (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ₁))
    (hcell : cell₁.hom =
      (α.inv ▷ (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f)) ≫
        (α_ _ _ _).hom ≫
        ((show W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ◁ cell.hom) ≫
        (α_ _ _ _).inv ≫
        (sq.hom ▷ (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)) ≫
        (α_ _ _ _).hom ≫
        ((show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ◁ β.hom))
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ s (stackFiniteLocallyFree_pullback pW₁ N))
    (hG₁ : G₁.IsInducedBy pZ₁ cell₁ q₀) (hZ : IsSeparatedDMFiniteType Z) (n : ℕ)
    (hp : IsFlatMorphismDMStacks p.left) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (hq : IsFlatMorphismDMStacks q.left) (hqn : IsPureRelativeDimensionDMStacks q.left n)
    (k : ℤ) (z : rationalChowGroup Z.X k) :
    rationalChowReindex (show k - (s : ℤ) + (n : ℤ) = k + (n : ℤ) - (s : ℤ) by ring)
        (rationalChowFlatPullback hW₁ hW q hq n hqn (k - (s : ℤ))
          (normalConeBundleVirtualPullback G hZ k z)) =
      normalConeBundleVirtualPullback G₁ hZ₁ (k + (n : ℤ))
        (rationalChowFlatPullback hZ₁ hZ p hp n hn k z) := by
  -- Step 1: 2-Cartesian squares and base-change maps of deformations and zero fibres
  have hsq_cell : IsTwoCartesianWithCell (F := W.X) (X := Z.X) (F' := W₁.X) (X' := Z₁.X)
      w.left p.left q.left w₁.left sq := by
    have hi : ∀ b : Scheme.{u}ᵒᵖ,
        Pseudofunctor.StrongTrans.isoApp sq ⟨b⟩ =
          Iso.mk (sq.hom.as.app ⟨b⟩) (sq.inv.as.app ⟨b⟩)
            (congrArg (fun m => m.as.app ⟨b⟩) sq.hom_inv_id)
            (congrArg (fun m => m.as.app ⟨b⟩) sq.inv_hom_id) :=
      fun b => Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom _ _)
    exact IsTwoCartesianWithCell.of_square
      { isGroupoidValued_source := fun b => W.X.isGroupoid b
        isGroupoidValued_target := fun b => Z.X.isGroupoid b
        isGroupoidValued_base := fun b => Z₁.X.isGroupoid b
        apex := W₁.X.toSchPseudofunctor
        fst := q.left
        snd := w₁.left
        comm := sq
        isEquivalence := fun b => by rw [hi b]; exact hsq b } rfl HEq.rfl HEq.rfl HEq.rfl
  have hsqW : IsTwoCartesian q.left w₁.left w.left p.left :=
    isTwoCartesian_of_withCell hsq_cell
  have hbase_cart : IsTwoCartesian pW w.left f pZ := by
    have hi : ∀ b : Scheme.{u}ᵒᵖ,
        Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩ =
          Iso.mk (cell.hom.as.app ⟨b⟩) (cell.inv.as.app ⟨b⟩)
            (congrArg (fun m => m.as.app ⟨b⟩) cell.hom_inv_id)
            (congrArg (fun m => m.as.app ⟨b⟩) cell.inv_hom_id) :=
      fun b => Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom _ _)
    exact ⟨{ isGroupoidValued_source := fun b => F₀.isGroupoid b
             isGroupoidValued_target := fun b => X₀.isGroupoid b
             isGroupoidValued_base := fun b => Z.X.isGroupoid b
             apex := W.X.toSchPseudofunctor
             fst := pW
             snd := w.left
             comm := cell
             isEquivalence := fun b => by rw [hi b]; exact hbase b }, rfl, HEq.rfl, HEq.rfl⟩
  have hw₁ : IsClosedImmersion w₁.left :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsqW)
        ((isClosedImmersion_iff_isRepresentableWith _).mp G.deformation.centreClosed))
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ :=
    exists_deformation_baseChange_flat p q hsqW G.deformation G₁.deformation hZ hZ₁
      G.deformationFinite G₁.deformationFinite hp hn
  obtain ⟨c, hc⟩ := exists_zero_fibre_map G.deformation G₁.deformation m hmpar
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  have hspec : ∀ (k₀ : ℤ) (x : rationalChowGroup Z.X k₀),
      rationalChowFlatPullback G₁.coneFinite G.coneFinite c hcflat n hcn k₀
          (stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
            G.openFlat G.openDim k₀ x) =
        stackDeformationSpecialization G₁.deformation hZ₁ G₁.deformationFinite G₁.parameterFlat
          G₁.openFlat G₁.openDim (k₀ + (n : ℤ))
          (rationalChowFlatPullback hZ₁ hZ p hp n hn k₀ x) :=
    fun k₀ x => stackDeformationSpecialization_flatPullback_of_isTwoCartesian p G.deformation
      G₁.deformation hZ hZ₁ G.deformationFinite G₁.deformationFinite G.parameterFlat
      G₁.parameterFlat G.openFlat G.openDim G₁.openFlat G₁.openDim hp n hn G.coneFinite
      G₁.coneFinite m hmpar hmsq hm hmn c hc hcflat hcn k₀ x
  -- Step 2: unpack IsInducedBy for G and G₁, lift κ on zero fibres, build bundle map u₀
  obtain ⟨χ, hcomm, hG_chart⟩ := (G.isInducedBy_iff pZ cell q₀).1 hG
  obtain ⟨χ₁, hcomm₁, hG₁_chart⟩ := (G₁.isInducedBy_iff pZ₁ cell₁ q₀).1 hG₁
  obtain ⟨μ, hμ⟩ := exists_twoCartesianCell hmsq
  obtain ⟨η, hη⟩ := exists_twoCartesianCell hc
  obtain ⟨κ, hκ_cart, hκ_eq⟩ := exists_zeroProjection_cell_isTwoCartesian
    G.deformation.centreClosed hsq_cell hcomm hcomm₁ hμ hη
  let τ_α := stackFiniteLocallyFree_pullback_presheafIso pW q.left pW₁ α N
  obtain ⟨u₀, hu₀_proj, hu₀_cart, hsec_u₀⟩ :=
    exists_bundleTotal_map_universal_withCell hW.1 hW₁.1
      (stackFiniteLocallyFree_pullback pW N) (stackFiniteLocallyFree_pullback pW₁ N)
      G.bundle G₁.bundle q.left τ_α
  have hu_base : u₀.vcomp (bundleTotalSpace hW.1 G.bundle).toBase =
      (bundleTotalSpace hW₁.1 G₁.bundle).toBase := by
    have h1 : (u₀.vcomp G.bundle.proj).vcomp W.toBase =
        (G₁.bundle.proj.vcomp q.left).vcomp W.toBase :=
      congrArg (fun k' => k'.vcomp W.toBase) hu₀_proj
    exact (congrArg (fun k' => u₀.vcomp k') (Over.w (bundleProj hW.1 G.bundle)).symm).trans
      ((vcomp_assoc_schemeStack u₀ G.bundle.proj W.toBase).trans (h1.trans
        ((vcomp_assoc_schemeStack G₁.bundle.proj q.left W.toBase).symm.trans
          ((congrArg (fun k' => G₁.bundle.proj.vcomp k') (Over.w q)).trans
            (Over.w (bundleProj hW₁.1 G₁.bundle))))))
  let u : StackOver.Hom (bundleTotalSpace hW₁.1 G₁.bundle) (bundleTotalSpace hW.1 G.bundle) :=
    Over.homMk u₀ hu_base
  -- Step 3: construct Θ : (c ≫ G.embed) ≫ V.proj ≅ (G₁.embed ≫ u₀) ≫ V.proj
  let C₁X := (G₁.deformation.zero.toStackOver G₁.deformation.total).X
  let CX := (G.deformation.zero.toStackOver G.deformation.total).X
  let Θ := inducedPullbackCompat_theta κ hu₀_proj χ χ₁
  have hΘ_app := inducedPullbackCompat_theta_app κ hu₀_proj χ χ₁
  have hΘ_cell := inducedPullbackCompat_theta_cell κ hu₀_proj χ χ₁
  -- Step 4: build compatible étale charts, compare universal sections at atlas point, descend
  obtain ⟨B, hB, j, hj, A, hA, a_BA, b_BA, hab_BA, sq_BA,
      B₁, hB₁, j₁, hj₁, hj₁_et, hj₁_surj, gW, gZ, hgZ_flat, hg_comm,
      sqB, a₁, b₁, ha₁_eq, hb₁_base, hab₁, sq₁⟩ :=
    exists_compatible_etale_charts hZ G.deformation.centreClosed hw₁ hbase_cart hpZ p q hsqW hps
      α β hcell
  obtain ⟨chartComp, sG, dB, cB, hsG, hsg, -, hdB_par, -, m_G, hm_G, hmap_G, hcompat_G⟩ :=
    hG_chart B hB j hj A hA a_BA b_BA hab_BA sq_BA
  obtain ⟨chartComp₁, sG₁, dB₁, cB₁, hsG₁, hsg₁, -, hdB₁_par, hcB₁_cart, m_G₁, hm_G₁, hmap_G₁,
      hcompat_G₁⟩ :=
    hG₁_chart B₁ hB₁ j₁ hj₁ A hA a₁ b₁ hab₁ sq₁
  have : Flat (show B₁.T ⟶ B.T from gZ.base) := hgZ_flat
  have hsec_at_y₀ := universal_section_eq_at_chart (cell := cell) hZ G p q α G₁ χ hcomm χ₁ hcomm₁ m hmpar μ c η κ
    hκ_eq u₀ hu₀_proj hsec_u₀ B j hj A hA a_BA b_BA sq_BA B₁ j₁ hj₁ gW gZ hg_comm sqB a₁ b₁ ha₁_eq
    hb₁_base sq₁ chartComp sG dB cB hsG hsg hdB_par m_G hm_G hmap_G hcompat_G chartComp₁ sG₁ dB₁ cB₁
    hsG₁ hsg₁ hdB₁_par m_G₁ hm_G₁ hmap_G₁ hcompat_G₁ Θ hΘ_app
  have hcB₁_et : IsRepresentableWith (HoldsViaSome @Etale) cB₁ :=
    isRepresentableWith_fst_of_isTwoCartesian hcB₁_cart hj₁_et
  have hcB₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) cB₁ :=
    isRepresentableWith_fst_of_isTwoCartesian hcB₁_cart hj₁_surj
  have hsec_all : ∀ y : C₁X.toSchPseudofunctor.CoGrothendieck,
      G.bundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.map (c.left.vcomp G.embed.left)).obj y)) =
        ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙
            CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso Θ).hom.app y).op
          (G.bundle.universal.1
            (op ((Pseudofunctor.CoGrothendieck.map (G₁.embed.left.vcomp u₀)).obj y))) :=
    universal_section_eq_of_atlas hW.1 (stackFiniteLocallyFree_pullback pW N) G.bundle cB₁ hcB₁_et
      hcB₁_surj (c.left.vcomp G.embed.left) (G₁.embed.left.vcomp u₀) Θ hsec_at_y₀
  -- Step 5: lift Θ to γ : c ≫ G.embed ≅ G₁.embed ≫ u₀, cancel Cartesian squares, apply virtual pullback lemma
  obtain ⟨γ, hγ⟩ := exists_iso_of_bundleTotal_universal_eq_withCell hW.1
    (stackFiniteLocallyFree_pullback pW N) G.bundle (c.left.vcomp G.embed.left)
    (G₁.embed.left.vcomp u₀) Θ hsec_all
  have hue_cell : IsTwoCartesianWithCell (F := CX) (X := G.bundle.total) (F' := C₁X)
      (X' := G₁.bundle.total) G.embed.left u₀ c.left G₁.embed.left γ :=
    inducedPullbackCompat_cancelCell hκ_cart hu₀_proj hu₀_cart χ χ₁ γ
      fun T x => (hγ T x).trans (hΘ_cell T x)
  have hue : IsTwoCartesian c.left G₁.embed.left G.embed.left u.left :=
    isTwoCartesian_of_withCell hue_cell
  have hu : IsTwoCartesian u.left (bundleProj hW₁.1 G₁.bundle).left (bundleProj hW.1 G.bundle).left
      q.left := isTwoCartesian_of_withCell hu₀_cart
  have hfinal := normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian
    (hW := hW) (hW₁ := hW₁) (hZ := hZ) (hZ₁ := hZ₁) s G G₁ p hp n hn q hq hqn hsqW c hcflat hcn
    hspec u hu hue k
  exact (LinearMap.congr_fun hfinal z).symm

end HodgeAtoms.Stack

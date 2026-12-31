module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_free_over_iso
import HodgeAtoms.Nodes.def.sheaf_tensor_yoneda

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms (sheafTensorYonedaIso sheafTensorYonedaIso_hom_unit
  liftTensorYoneda liftTensorYoneda_apply ext_tensor_yoneda)

namespace HodgeAtoms.Stack

universe w

section LocalGenTransport

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

private lemma moduleInverseImageOverTransportIso_any
    (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w})
    {X0 : C} {Y0 : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj X0))).obj.obj (op Y0))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)}
    (e : M₁.over X0 ≅ M₂.over X0) :
    Nonempty
      (((CategoryTheory.Sheaf.moduleInverseImage f R).obj M₁).over Y0 ≅
        ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M₂).over Y0) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X₁ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁
  let X₂ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂
  let TR := (sheafCompose J (forget CommRingCat.{w})).obj R
  let H := (presheafToSheaf J (Type w)).obj (yoneda.obj X0)
  let η : yoneda.obj X0 ⟶ H.obj := (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X0)
  let uFwd : X₁.obj ⊗ yoneda.obj X0 ⟶ X₂.obj :=
    { app := fun U => ↾(fun x => (e.hom.val.app (op (Over.mk x.2))) x.1 :
        M₁.val.obj U × (U.unop ⟶ X0) → M₂.val.obj U)
      naturality := fun {U₁ U₂} g => by
        ext ⟨x, h⟩
        exact PresheafOfModules.naturality_apply e.hom.val
          (Over.homMk g.unop rfl : Over.mk (g.unop ≫ h) ⟶ Over.mk h).op x }
  let uInv : X₂.obj ⊗ yoneda.obj X0 ⟶ X₁.obj :=
    { app := fun U => ↾(fun x => (e.inv.val.app (op (Over.mk x.2))) x.1 :
        M₂.val.obj U × (U.unop ⟶ X0) → M₁.val.obj U)
      naturality := fun {U₁ U₂} g => by
        ext ⟨x, h⟩
        exact PresheafOfModules.naturality_apply e.inv.val
          (Over.homMk g.unop rfl : Over.mk (g.unop ≫ h) ⟶ Over.mk h).op x }
  let φ : X₁ ⊗ H ⟶ X₂ := liftTensorYoneda (J := J) X0 uFwd
  let ψ : X₂ ⊗ H ⟶ X₁ := liftTensorYoneda (J := J) X0 uInv
  have hInvL : CartesianMonoidalCategory.lift φ (snd X₁ H) ≫ ψ = fst X₁ H := by
    apply ext_tensor_yoneda (J := J) X0
    intro U x h
    change ψ.hom.app U (φ.hom.app U (x, η.app U h), η.app U h) = x
    rw [liftTensorYoneda_apply, liftTensorYoneda_apply]
    change (e.inv.val.app (op (Over.mk h))) ((e.hom.val.app (op (Over.mk h))) x) = x
    exact congrArg (fun ξ => ξ.val.app (op (Over.mk h)) x) e.hom_inv_id
  have hInvR : CartesianMonoidalCategory.lift ψ (snd X₂ H) ≫ φ = fst X₂ H := by
    apply ext_tensor_yoneda (J := J) X0
    intro U y h
    change φ.hom.app U (ψ.hom.app U (y, η.app U h), η.app U h) = y
    rw [liftTensorYoneda_apply, liftTensorYoneda_apply]
    change (e.hom.val.app (op (Over.mk h))) ((e.inv.val.app (op (Over.mk h))) y) = y
    exact congrArg (fun ξ => ξ.val.app (op (Over.mk h)) y) e.inv_hom_id
  have hAdd : ((CategoryTheory.Sheaf.moduleSheafAdditiveObject R M₁).add ▷ H) ≫ φ =
      CartesianMonoidalCategory.lift ((fst X₁ X₁ ▷ H) ≫ φ) ((snd X₁ X₁ ▷ H) ≫ φ) ≫
        (CategoryTheory.Sheaf.moduleSheafAdditiveObject R M₂).add := by
    apply ext_tensor_yoneda (J := J) X0
    intro U ⟨x₁, x₂⟩ h
    let x₁' : M₁.val.obj U := x₁
    let x₂' : M₁.val.obj U := x₂
    have h0 := liftTensorYoneda_apply (J := J) X0 uFwd U (x₁' + x₂') h
    have h1 := liftTensorYoneda_apply (J := J) X0 uFwd U x₁' h
    have h2 := liftTensorYoneda_apply (J := J) X0 uFwd U x₂' h
    change φ.hom.app U (x₁' + x₂', η.app U h) =
      (show M₂.val.obj U from φ.hom.app U (x₁', η.app U h)) +
      (show M₂.val.obj U from φ.hom.app U (x₂', η.app U h))
    rw [h0, h1, h2]
    exact (e.hom.val.app (op (Over.mk h))).hom.map_add x₁' x₂'
  have hSmul : (CategoryTheory.Sheaf.moduleSheafScalarAction R M₁ ▷ H) ≫ φ =
      CartesianMonoidalCategory.lift (fst (TR ⊗ X₁) H ≫ fst TR X₁) ((snd TR X₁ ▷ H) ≫ φ) ≫
        CategoryTheory.Sheaf.moduleSheafScalarAction R M₂ := by
    apply ext_tensor_yoneda (J := J) X0
    intro U ⟨r, x⟩ h
    let r' : (ringCatSheaf R).obj.obj U := r
    let x' : M₁.val.obj U := x
    have h0 := liftTensorYoneda_apply (J := J) X0 uFwd U (r' • x') h
    have h1 := liftTensorYoneda_apply (J := J) X0 uFwd U x' h
    change φ.hom.app U (r' • x', η.app U h) =
      r' • (show M₂.val.obj U from φ.hom.app U (x', η.app U h))
    rw [h0, h1]
    exact (e.hom.val.app (op (Over.mk h))).hom.map_smul r' x'
  let φL : f.L.obj X₁ ⊗ f.L.obj H ⟶ f.L.obj X₂ := Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ
  let ψL : f.L.obj X₂ ⊗ f.L.obj H ⟶ f.L.obj X₁ := Functor.LaxMonoidal.μ f.L X₂ H ≫ f.L.map ψ
  have hInvL' : CartesianMonoidalCategory.lift φL (snd (f.L.obj X₁) (f.L.obj H)) ≫ ψL =
      fst (f.L.obj X₁) (f.L.obj H) := by
    have h1 : CartesianMonoidalCategory.lift φL (snd (f.L.obj X₁) (f.L.obj H)) ≫
        Functor.LaxMonoidal.μ f.L X₂ H =
        Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map (CartesianMonoidalCategory.lift φ (snd X₁ H)) := by
      apply (cancel_mono (Functor.OplaxMonoidal.δ f.L X₂ H)).mp
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L X₂ H ≫ fst (f.L.obj X₂) (f.L.obj H) =
            f.L.map (fst X₂ H) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L X₂ H ≫ snd (f.L.obj X₂) (f.L.obj H) =
            f.L.map (snd X₂ H) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        have hμ : Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map (snd X₁ H) =
            snd (f.L.obj X₁) (f.L.obj H) := by simp
        exact hμ.symm
    dsimp only [ψL]
    rw [reassoc_of% h1, ← f.L.map_comp, hInvL]
    simp
  have hInvR' : CartesianMonoidalCategory.lift ψL (snd (f.L.obj X₂) (f.L.obj H)) ≫ φL =
      fst (f.L.obj X₂) (f.L.obj H) := by
    have h1 : CartesianMonoidalCategory.lift ψL (snd (f.L.obj X₂) (f.L.obj H)) ≫
        Functor.LaxMonoidal.μ f.L X₁ H =
        Functor.LaxMonoidal.μ f.L X₂ H ≫ f.L.map (CartesianMonoidalCategory.lift ψ (snd X₂ H)) := by
      apply (cancel_mono (Functor.OplaxMonoidal.δ f.L X₁ H)).mp
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L X₁ H ≫ fst (f.L.obj X₁) (f.L.obj H) =
            f.L.map (fst X₁ H) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L X₁ H ≫ snd (f.L.obj X₁) (f.L.obj H) =
            f.L.map (snd X₁ H) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        have hμ : Functor.LaxMonoidal.μ f.L X₂ H ≫ f.L.map (snd X₂ H) =
            snd (f.L.obj X₂) (f.L.obj H) := by simp
        exact hμ.symm
    dsimp only [φL]
    rw [reassoc_of% h1, ← f.L.map_comp, hInvR]
    simp
  have hAdd' : ((CategoryTheory.Sheaf.moduleInverseImageOperations f R M₁).1 ▷ f.L.obj H) ≫ φL =
      CartesianMonoidalCategory.lift
        ((fst (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫ φL)
        ((snd (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫ φL) ≫
        (CategoryTheory.Sheaf.moduleInverseImageOperations f R M₂).1 := by
    let : AddGrpObj X₁ := CategoryTheory.Sheaf.moduleSheafAdditiveObject R M₁
    let : AddGrpObj X₂ := CategoryTheory.Sheaf.moduleSheafAdditiveObject R M₂
    have hL : ((Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (AddMonObj.add (X := X₁))) ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ =
        (Functor.LaxMonoidal.μ f.L X₁ X₁ ▷ f.L.obj H) ≫ Functor.LaxMonoidal.μ f.L (X₁ ⊗ X₁) H ≫
          f.L.map ((AddMonObj.add (X := X₁) ▷ H) ≫ φ) := by
      erw [MonoidalCategory.comp_whiskerRight, Category.assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc, ← f.L.map_comp]
      rfl
    have hR : CartesianMonoidalCategory.lift
          ((fst (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫ φL)
          ((snd (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫ φL) ≫
        Functor.LaxMonoidal.μ f.L X₂ X₂ =
        (Functor.LaxMonoidal.μ f.L X₁ X₁ ▷ f.L.obj H) ≫ Functor.LaxMonoidal.μ f.L (X₁ ⊗ X₁) H ≫
          f.L.map (CartesianMonoidalCategory.lift ((fst X₁ X₁ ▷ H) ≫ φ) ((snd X₁ X₁ ▷ H) ≫ φ)) := by
      apply (cancel_mono (Functor.OplaxMonoidal.δ f.L X₂ X₂)).mp
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L X₂ X₂ ≫ fst (f.L.obj X₂) (f.L.obj X₂) =
            f.L.map (fst X₂ X₂) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
          f.L.map_comp]
        dsimp only [φL]
        erw [← Functor.LaxMonoidal.μ_natural_left_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc]
        have hμ : Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (fst X₁ X₁) =
            fst (f.L.obj X₁) (f.L.obj X₁) := by simp
        erw [hμ]; rfl
      · rw [Category.assoc, Category.assoc, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L X₂ X₂ ≫ snd (f.L.obj X₂) (f.L.obj X₂) =
            f.L.map (snd X₂ X₂) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
          f.L.map_comp]
        dsimp only [φL]
        erw [← Functor.LaxMonoidal.μ_natural_left_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc]
        have hμ : Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (snd X₁ X₁) =
            snd (f.L.obj X₁) (f.L.obj X₁) := by simp
        erw [hμ]; rfl
    change ((Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (AddMonObj.add (X := X₁))) ▷ f.L.obj H) ≫ φL =
      CartesianMonoidalCategory.lift _ _ ≫
        (Functor.LaxMonoidal.μ f.L X₂ X₂ ≫ f.L.map (AddMonObj.add (X := X₂)))
    rw [hL, hAdd, f.L.map_comp, ← Category.assoc, ← Category.assoc,
      Category.assoc _ (Functor.LaxMonoidal.μ f.L (X₁ ⊗ X₁) H), ← hR, Category.assoc]
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)
  let eR : f.L.obj TR ≅ SR :=
    (CategoryTheory.Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f).app R
  have hSmul' : ((CategoryTheory.Sheaf.moduleInverseImageOperations f R M₁).2.2.2 ▷ f.L.obj H) ≫ φL =
      CartesianMonoidalCategory.lift (fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫ fst SR (f.L.obj X₁))
        ((snd SR (f.L.obj X₁) ▷ f.L.obj H) ≫ φL) ≫
        (CategoryTheory.Sheaf.moduleInverseImageOperations f R M₂).2.2.2 := by
    have hL : (((eR.inv ▷ f.L.obj X₁) ≫ Functor.LaxMonoidal.μ f.L TR X₁ ≫
          f.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M₁)) ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ =
        ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫ (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
          Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
          f.L.map ((CategoryTheory.Sheaf.moduleSheafScalarAction R M₁ ▷ H) ≫ φ) := by
      have hW3 : ∀ {A B C D E : Sheaf K (Type w)} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D),
          (a ≫ b ≫ c) ▷ E = (a ▷ E) ≫ (b ▷ E) ≫ (c ▷ E) := fun _ _ _ => by
        apply InducedCategory.hom_ext; simp
      rw [hW3, Category.assoc, Category.assoc]
      congr 1; congr 1
      erw [Functor.LaxMonoidal.μ_natural_left_assoc, ← f.L.map_comp]
      rfl
    have hR : CartesianMonoidalCategory.lift
          (fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫ fst SR (f.L.obj X₁))
          ((snd SR (f.L.obj X₁) ▷ f.L.obj H) ≫ φL) ≫
        (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ =
        ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫ (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
          Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
          f.L.map (CartesianMonoidalCategory.lift (fst (TR ⊗ X₁) H ≫ fst TR X₁) ((snd TR X₁ ▷ H) ≫ φ)) := by
      apply (cancel_mono (Functor.OplaxMonoidal.δ f.L TR X₂)).mp
      have hid : (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ ≫
          Functor.OplaxMonoidal.δ f.L TR X₂ = eR.inv ▷ f.L.obj X₂ := by
        rw [Functor.Monoidal.μ_δ]; exact Category.comp_id _
      rw [Category.assoc, Category.assoc, hid]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        erw [CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L TR X₂ ≫ fst (f.L.obj TR) (f.L.obj X₂) =
            f.L.map (fst TR X₂) := by simp
        rw [hδ, Category.assoc (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H),
          ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, f.L.map_comp]
        have hμ1 : Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫ f.L.map (fst (TR ⊗ X₁) H) =
            fst (f.L.obj (TR ⊗ X₁)) (f.L.obj H) := by simp
        have hμ2 : Functor.LaxMonoidal.μ f.L TR X₁ ≫ f.L.map (fst TR X₁) =
            fst (f.L.obj TR) (f.L.obj X₁) := by simp
        have h1 : (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
            fst (f.L.obj (TR ⊗ X₁)) (f.L.obj H) =
            fst (f.L.obj TR ⊗ f.L.obj X₁) (f.L.obj H) ≫ Functor.LaxMonoidal.μ f.L TR X₁ :=
          CartesianMonoidalCategory.whiskerRight_fst _ _
        have h2 : ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫
            fst (f.L.obj TR ⊗ f.L.obj X₁) (f.L.obj H) =
            fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫ (eR.inv ▷ f.L.obj X₁) :=
          CartesianMonoidalCategory.whiskerRight_fst _ _
        have h3 : (eR.inv ▷ f.L.obj X₁) ≫ fst (f.L.obj TR) (f.L.obj X₁) =
            fst SR (f.L.obj X₁) ≫ eR.inv :=
          CartesianMonoidalCategory.whiskerRight_fst _ _
        rw [reassoc_of% hμ1, reassoc_of% h1, reassoc_of% h2, hμ2, h3, Category.assoc]
      · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        erw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
        have hδ : Functor.OplaxMonoidal.δ f.L TR X₂ ≫ snd (f.L.obj TR) (f.L.obj X₂) =
            f.L.map (snd TR X₂) := by simp
        rw [hδ, Category.assoc (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H),
          ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, f.L.map_comp]
        dsimp only [φL]
        have hμ2 : Functor.LaxMonoidal.μ f.L TR X₁ ≫ f.L.map (snd TR X₁) =
            snd (f.L.obj TR) (f.L.obj X₁) := by simp
        have hStep : (eR.inv ▷ f.L.obj X₁) ≫ Functor.LaxMonoidal.μ f.L TR X₁ ≫ f.L.map (snd TR X₁) =
            snd SR (f.L.obj X₁) := by
          rw [hμ2]
          erw [CartesianMonoidalCategory.whiskerRight_snd]
        erw [← Functor.LaxMonoidal.μ_natural_left_assoc]
        have hW : ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫ (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
            (f.L.map (snd TR X₁) ▷ f.L.obj H) = snd SR (f.L.obj X₁) ▷ f.L.obj H := by
          have hW3' : ∀ {A B C D E : Sheaf K (Type w)} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D),
              (a ≫ b ≫ c) ▷ E = (a ▷ E) ≫ (b ▷ E) ≫ (c ▷ E) := fun _ _ _ => by
            apply InducedCategory.hom_ext; simp
          rw [← hW3', hStep]
        rw [← reassoc_of% hW]; rfl
    change (((eR.inv ▷ f.L.obj X₁) ≫ Functor.LaxMonoidal.μ f.L TR X₁ ≫
          f.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M₁)) ▷ f.L.obj H) ≫ φL =
      CartesianMonoidalCategory.lift _ _ ≫
        (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ ≫
        f.L.map (CategoryTheory.Sheaf.moduleSheafScalarAction R M₂)
    rw [hL, hSmul, f.L.map_comp]
    rw [← Category.assoc ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H),
      ← Category.assoc _ (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H),
      ← Category.assoc _ (f.L.map _)]
    have hR' : ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H ≫ Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
        f.L.map (CartesianMonoidalCategory.lift (fst (TR ⊗ X₁) H ≫ fst TR X₁) ((snd TR X₁ ▷ H) ≫ φ)) =
        CartesianMonoidalCategory.lift
          (fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫ fst SR (f.L.obj X₁))
          ((snd SR (f.L.obj X₁) ▷ f.L.obj H) ≫ φL) ≫
        (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ := by
      rw [Category.assoc]; exact hR.symm
    rw [Category.assoc _ (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H), hR', Category.assoc, Category.assoc]
  let pAt (W : (Over Y0)ᵒᵖ) : (f.L.obj H).obj.obj (op W.unop.left) :=
    (f.L.obj H).obj.map W.unop.hom.op p
  have hpAt_nat : ∀ {W₁ W₂ : (Over Y0)ᵒᵖ} (k : W₁ ⟶ W₂),
      (f.L.obj H).obj.map k.unop.left.op (pAt W₁) = pAt W₂ := by
    intro W₁ W₂ k
    dsimp only [pAt]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]
  have hprod_map : ∀ {A B : Sheaf K (Type w)} {U₁ U₂ : Dᵒᵖ} (g : U₁ ⟶ U₂)
      (a : A.obj.obj U₁) (b : B.obj.obj U₁),
      (A ⊗ B).obj.map g (a, b) = (A.obj.map g a, B.obj.map g b) := by
    intro A B U₁ U₂ g a b
    apply Prod.ext
    · exact congrArg (fun η => η (a, b)) ((fst A B).hom.naturality g)
    · exact congrArg (fun η => η (a, b)) ((snd A B).hom.naturality g)
  let N₁ := ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M₁).over Y0
  let N₂ := ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M₂).over Y0
  let homMap : N₁ ⟶ N₂ :=
    { val :=
        { app := fun W =>
            ModuleCat.ofHom
              (R := ((ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over Y0).obj.obj W)
              (X := N₁.val.obj W)
              (Y := N₂.val.obj W)
              { toFun := fun x => φL.hom.app (op W.unop.left) (x, pAt W)
                map_add' := fun x₁ x₂ => by
                  exact congrArg (fun η => η.hom.app (op W.unop.left) ((x₁, x₂), pAt W)) hAdd'
                map_smul' := fun r x => by
                  exact congrArg (fun η => η.hom.app (op W.unop.left) ((r, x), pAt W)) hSmul' }
          naturality := fun {W₁ W₂} k => by
            ext x
            let x' : (f.L.obj X₁).obj.obj (op W₁.unop.left) := x
            have hnat := congrArg (fun ξ => ξ (x', pAt W₁))
              (φL.hom.naturality k.unop.left.op)
            change φL.hom.app (op W₂.unop.left)
                ((f.L.obj X₁).obj.map k.unop.left.op x', pAt W₂) =
              (f.L.obj X₂).obj.map k.unop.left.op (φL.hom.app (op W₁.unop.left) (x', pAt W₁))
            rw [← hpAt_nat k, ← hprod_map]
            simpa only [ConcreteCategory.comp_apply] using hnat } }
  let invMap : N₂ ⟶ N₁ :=
    { val :=
        { app := fun W =>
            ModuleCat.ofHom
              (R := ((ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over Y0).obj.obj W)
              (X := N₂.val.obj W)
              (Y := N₁.val.obj W)
              { toFun := fun y => ψL.hom.app (op W.unop.left) (y, pAt W)
                map_add' := fun y₁ y₂ => by
                  have hinj : ∀ a b : N₁.val.obj W,
                      φL.hom.app (op W.unop.left) (a, pAt W) =
                      φL.hom.app (op W.unop.left) (b, pAt W) → a = b := fun a b hab => by
                    have ha := congrArg (fun η => η.hom.app (op W.unop.left) (a, pAt W)) hInvL'
                    have hb := congrArg (fun η => η.hom.app (op W.unop.left) (b, pAt W)) hInvL'
                    change ψL.hom.app (op W.unop.left) (φL.hom.app (op W.unop.left) (a, pAt W), pAt W) = a at ha
                    change ψL.hom.app (op W.unop.left) (φL.hom.app (op W.unop.left) (b, pAt W), pAt W) = b at hb
                    rw [← ha, ← hb, hab]
                  apply hinj
                  let z₁ : N₁.val.obj W := ψL.hom.app (op W.unop.left) (y₁, pAt W)
                  let z₂ : N₁.val.obj W := ψL.hom.app (op W.unop.left) (y₂, pAt W)
                  have hR1 : (homMap.val.app W) (ψL.hom.app (op W.unop.left) (y₁ + y₂, pAt W)) = y₁ + y₂ :=
                    congrArg (fun η => η.hom.app (op W.unop.left) (y₁ + y₂, pAt W)) hInvR'
                  have hR2 : (homMap.val.app W) z₁ = y₁ :=
                    congrArg (fun η => η.hom.app (op W.unop.left) (y₁, pAt W)) hInvR'
                  have hR3 : (homMap.val.app W) z₂ = y₂ :=
                    congrArg (fun η => η.hom.app (op W.unop.left) (y₂, pAt W)) hInvR'
                  have hA : (homMap.val.app W) (z₁ + z₂) = (homMap.val.app W) z₁ + (homMap.val.app W) z₂ :=
                    (homMap.val.app W).hom.map_add z₁ z₂
                  change (homMap.val.app W) (ψL.hom.app (op W.unop.left) (y₁ + y₂, pAt W)) =
                    (homMap.val.app W) (z₁ + z₂)
                  rw [hR1, hA, hR2, hR3]
                map_smul' := fun r y => by
                  have hinj : ∀ a b : N₁.val.obj W,
                      φL.hom.app (op W.unop.left) (a, pAt W) =
                      φL.hom.app (op W.unop.left) (b, pAt W) → a = b := fun a b hab => by
                    have ha := congrArg (fun η => η.hom.app (op W.unop.left) (a, pAt W)) hInvL'
                    have hb := congrArg (fun η => η.hom.app (op W.unop.left) (b, pAt W)) hInvL'
                    change ψL.hom.app (op W.unop.left) (φL.hom.app (op W.unop.left) (a, pAt W), pAt W) = a at ha
                    change ψL.hom.app (op W.unop.left) (φL.hom.app (op W.unop.left) (b, pAt W), pAt W) = b at hb
                    rw [← ha, ← hb, hab]
                  apply hinj
                  let z : N₁.val.obj W := ψL.hom.app (op W.unop.left) (y, pAt W)
                  have hR1 : (homMap.val.app W) (ψL.hom.app (op W.unop.left) (r • y, pAt W)) = r • y :=
                    congrArg (fun η => η.hom.app (op W.unop.left) (r • y, pAt W)) hInvR'
                  have hR2 : (homMap.val.app W) z = y :=
                    congrArg (fun η => η.hom.app (op W.unop.left) (y, pAt W)) hInvR'
                  have hS : (homMap.val.app W) (r • z) = r • (homMap.val.app W) z :=
                    (homMap.val.app W).hom.map_smul r z
                  change (homMap.val.app W) (ψL.hom.app (op W.unop.left) (r • y, pAt W)) =
                    (homMap.val.app W) (r • z)
                  rw [hR1, hS, hR2] }
          naturality := fun {W₁ W₂} k => by
            ext y
            let y' : (f.L.obj X₂).obj.obj (op W₁.unop.left) := y
            have hnat := congrArg (fun ξ => ξ (y', pAt W₁))
              (ψL.hom.naturality k.unop.left.op)
            change ψL.hom.app (op W₂.unop.left)
                ((f.L.obj X₂).obj.map k.unop.left.op y', pAt W₂) =
              (f.L.obj X₁).obj.map k.unop.left.op (ψL.hom.app (op W₁.unop.left) (y', pAt W₁))
            rw [← hpAt_nat k, ← hprod_map]
            simpa only [ConcreteCategory.comp_apply] using hnat } }
  refine ⟨{ hom := homMap, inv := invMap, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · ext W x
    change ψL.hom.app (op W.unop.left) (φL.hom.app (op W.unop.left) (x, pAt W), pAt W) = x
    exact congrArg (fun η => η.hom.app (op W.unop.left) (x, pAt W)) hInvL'
  · ext W y
    change φL.hom.app (op W.unop.left) (ψL.hom.app (op W.unop.left) (y, pAt W), pAt W) = y
    exact congrArg (fun η => η.hom.app (op W.unop.left) (y, pAt W)) hInvR'

private lemma moduleInverseImage_additive (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) :
    (CategoryTheory.Sheaf.moduleInverseImage f R).Additive := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  refine ⟨fun {M N} {h₁ h₂} => ?_⟩
  let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M
  let Y := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj N
  let φ₁ : X ⟶ Y := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h₁
  let φ₂ : X ⟶ Y := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h₂
  let φ12 : X ⟶ Y := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map (h₁ + h₂)
  have hSum : φ12 = CartesianMonoidalCategory.lift φ₁ φ₂ ≫
      (CategoryTheory.Sheaf.moduleSheafAdditiveObject R N).add := by
    apply InducedCategory.hom_ext
    ext U x
    rfl
  have hL : f.L.map φ12 = CartesianMonoidalCategory.lift (f.L.map φ₁) (f.L.map φ₂) ≫
      (CategoryTheory.Sheaf.moduleInverseImageOperations f R N).1 := by
    let : AddGrpObj Y := CategoryTheory.Sheaf.moduleSheafAdditiveObject R N
    have hLift : CartesianMonoidalCategory.lift (f.L.map φ₁) (f.L.map φ₂) ≫
        Functor.LaxMonoidal.μ f.L Y Y = f.L.map (CartesianMonoidalCategory.lift φ₁ φ₂) := by
      apply (cancel_mono (Functor.OplaxMonoidal.δ f.L Y Y)).mp
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L Y Y ≫ fst (f.L.obj Y) (f.L.obj Y) =
            f.L.map (fst Y Y) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst]
      · rw [CartesianMonoidalCategory.lift_snd, Category.assoc]
        have hδ : Functor.OplaxMonoidal.δ f.L Y Y ≫ snd (f.L.obj Y) (f.L.obj Y) =
            f.L.map (snd Y Y) := by simp
        rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd]
    change f.L.map φ12 = CartesianMonoidalCategory.lift (f.L.map φ₁) (f.L.map φ₂) ≫
      Functor.LaxMonoidal.μ f.L Y Y ≫ f.L.map (AddMonObj.add (X := Y))
    rw [reassoc_of% hLift, ← f.L.map_comp, hSum]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun η => η.hom.app V x) hL

private noncomputable def biproductIsoOfAdditive {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Preadditive B] [HasFiniteBiproducts A] [HasFiniteBiproducts B]
    (G : A ⥤ B) [G.Additive] {ι : Type w} [Finite ι] (F : ι → A) :
    G.obj (⨁ F) ≅ ⨁ (fun k => G.obj (F k)) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  refine
    { hom := biproduct.lift (fun k => G.map (biproduct.π F k))
      inv := biproduct.desc (fun k => G.map (biproduct.ι F k))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [biproduct.lift_desc]
    have hsum : (∑ k : ι, G.map (biproduct.π F k) ≫ G.map (biproduct.ι F k)) =
        G.map (∑ k : ι, biproduct.π F k ≫ biproduct.ι F k) := by
      rw [G.map_sum]
      exact Finset.sum_congr rfl fun k _ => (G.map_comp _ _).symm
    rw [hsum, biproduct.total, G.map_id]
  · apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro k
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
      ← G.map_comp, biproduct.ι_π, biproduct.ι_π]
    split_ifs with h
    · subst h; simp [G.map_id]
    · simp [G.map_zero]

private noncomputable def biproductIsoFreeRing {E : Type w} [Category.{w} E]
    {T : GrothendieckTopology E} (S : Sheaf T RingCat.{w})
    [HasWeakSheafify T AddCommGrpCat.{w}] [T.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (ι : Type w) [Finite ι] :
    ⨁ (fun _ : ι => _root_.SheafOfModules.unit S) ≅ _root_.SheafOfModules.free (R := S) ι :=
  (biproduct.isColimit _).coconePointUniqueUpToIso (_root_.SheafOfModules.isColimitFreeCofan ι)

end LocalGenTransport

/-- A family of local generators with isomorphism maps pulls back over any target chart
mapping to its inverse image: the slice of the module inverse image is free on the pulled-back
generator index set. -/
@[blueprint "module_inverse_image_local_generators_over_free_iso"]
theorem moduleInverseImage_localGenerators_over_freeIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [q.IsLocallyFreeData] [q.IsFiniteType]
    {I : Type w} (Y : I → D) (index : I → q.I)
    (p : ∀ i, (f.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj (q.X (index i))))).obj.obj (op (Y i))) :
    ∀ i, Nonempty
      (_root_.SheafOfModules.free
        (R := (ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage f).obj R)).over (Y i))
        ((q.generators (index i)).I) ≅
      ((CategoryTheory.Sheaf.moduleInverseImage f R).obj M).over (Y i)) := by
  intro i
  let j := index i
  let X0 := q.X j
  let Y0 := Y i
  let ι := (q.generators j).I
  have : Finite ι := (SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := q) j).finite
  have : IsIso (q.generators j).π := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q) j
  have : (CategoryTheory.Sheaf.moduleInverseImage f R).Additive :=
    moduleInverseImage_additive f R
  let BR : SheafOfModules.{w} (ringCatSheaf R) :=
    ⨁ (fun _ : ι => _root_.SheafOfModules.unit (ringCatSheaf R))
  let eOverX0 : BR.over X0 ≅ ⨁ (fun _ : ι => _root_.SheafOfModules.unit ((ringCatSheaf R).over X0)) :=
    biproductIsoOfAdditive (SheafOfModules.overFunctor (ringCatSheaf R) X0)
      (fun _ : ι => _root_.SheafOfModules.unit (ringCatSheaf R))
  let eFreeX0 : ⨁ (fun _ : ι => _root_.SheafOfModules.unit ((ringCatSheaf R).over X0)) ≅
      _root_.SheafOfModules.free (R := (ringCatSheaf R).over X0) ι :=
    biproductIsoFreeRing ((ringCatSheaf R).over X0) ι
  let eX0 : BR.over X0 ≅ M.over X0 :=
    eOverX0 ≪≫ eFreeX0 ≪≫ asIso (q.generators j).π
  obtain ⟨eTransport⟩ := moduleInverseImageOverTransportIso_any f R (p i) eX0
  let S := (CategoryTheory.Sheaf.ringedInverseImage f).obj R
  let eF : (CategoryTheory.Sheaf.moduleInverseImage f R).obj BR ≅
      ⨁ (fun _ : ι => (CategoryTheory.Sheaf.moduleInverseImage f R).obj
        (_root_.SheafOfModules.unit (ringCatSheaf R))) :=
    biproductIsoOfAdditive (CategoryTheory.Sheaf.moduleInverseImage f R)
      (fun _ : ι => _root_.SheafOfModules.unit (ringCatSheaf R))
  let eOverY0 : ((CategoryTheory.Sheaf.moduleInverseImage f R).obj BR).over Y0 ≅
      ⨁ (fun _ : ι => ((CategoryTheory.Sheaf.moduleInverseImage f R).obj
        (_root_.SheafOfModules.unit (ringCatSheaf R))).over Y0) :=
    (SheafOfModules.overFunctor (ringCatSheaf S) Y0).mapIso eF ≪≫
      biproductIsoOfAdditive (SheafOfModules.overFunctor (ringCatSheaf S) Y0)
        (fun _ : ι => (CategoryTheory.Sheaf.moduleInverseImage f R).obj
          (_root_.SheafOfModules.unit (ringCatSheaf R)))
  obtain ⟨eUnit⟩ := moduleInverseImageFreeOverIso f R Y0
  let eUnits : ⨁ (fun _ : ι => _root_.SheafOfModules.unit ((ringCatSheaf S).over Y0)) ≅
      ⨁ (fun _ : ι => ((CategoryTheory.Sheaf.moduleInverseImage f R).obj
        (_root_.SheafOfModules.unit (ringCatSheaf R))).over Y0) :=
    biproduct.mapIso (fun _ : ι => eUnit)
  let eFreeY0 : _root_.SheafOfModules.free (R := (ringCatSheaf S).over Y0) ι ≅
      ⨁ (fun _ : ι => _root_.SheafOfModules.unit ((ringCatSheaf S).over Y0)) :=
    (biproductIsoFreeRing ((ringCatSheaf S).over Y0) ι).symm
  exact ⟨eFreeY0 ≪≫ eUnits ≪≫ eOverY0.symm ≪≫ eTransport⟩

end HodgeAtoms.Stack

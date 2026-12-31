module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- `sectionOfFLFHom` is natural with respect to isomorphisms of source and target finite locally
free sheaves. -/
theorem sectionOfFLFHom_iso_compat {T : Scheme.{u}}
    {L₁ L₂ M₁ M₂ : FiniteLocallyFreeSheaf T}
    (α : L₁ ≅ L₂) (β : M₁ ≅ M₂)
    (b₁ : L₁.obj ⟶ M₁.obj) (b₂ : L₂.obj ⟶ M₂.obj)
    (h : α.hom.hom ≫ b₂ = b₁ ≫ β.hom.hom) :
    sectionOfFLFHom b₁ ≫ (β.hom.hom ⊗ₘ (MonoidalClosed.pre α.inv.hom).app (𝟙_ T.Modules)) =
      sectionOfFLFHom b₂ := by
  haveI : L₁.obj.IsLocallyFree := L₁.property.1
  haveI : L₁.obj.IsFinitePresentation := L₁.property.2
  haveI : L₂.obj.IsLocallyFree := L₂.property.1
  haveI : L₂.obj.IsFinitePresentation := L₂.property.2
  haveI : IsIso (TauCeti.dualTensorIhom L₁.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree L₁.obj
  haveI : IsIso ((TauCeti.dualTensorIhom L₁.obj).app M₁.obj) := inferInstance
  haveI : IsIso (TauCeti.dualTensorIhom L₂.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree L₂.obj
  haveI : IsIso ((TauCeti.dualTensorIhom L₂.obj).app M₂.obj) := inferInstance
  let d : (L₁.obj ⟶[T.Modules] 𝟙_ T.Modules) ⟶ (L₂.obj ⟶[T.Modules] 𝟙_ T.Modules) :=
    (MonoidalClosed.pre α.inv.hom).app (𝟙_ T.Modules)
  have hα1 : α.hom.hom ≫ α.inv.hom = 𝟙 L₁.obj := congrArg (fun f => f.hom) α.hom_inv_id
  have hα2 : α.inv.hom ≫ α.hom.hom = 𝟙 L₂.obj := congrArg (fun f => f.hom) α.inv_hom_id
  have hb : b₁ ≫ β.hom.hom = α.hom.hom ≫ b₂ := h.symm
  have hcurry : MonoidalClosed.curry' b₁ ≫ (ihom L₁.obj).map β.hom.hom =
      MonoidalClosed.curry' b₂ ≫ (MonoidalClosed.pre α.hom.hom).app M₂.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [show (L₁.obj ◁ (ihom L₁.obj).map β.hom.hom) ≫ (ihom.ev L₁.obj).app M₂.obj =
        (ihom.ev L₁.obj).app M₁.obj ≫ β.hom.hom from by simp]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev]
    rw [MonoidalCategory.whisker_exchange_assoc]
    rw [← Category.assoc (L₁.obj ◁ MonoidalClosed.curry' b₁), ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.curry', MonoidalClosed.uncurry_curry, Category.assoc, hb]
    rw [← MonoidalClosed.uncurry_eq,
      MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
    rw [← Category.assoc (α.hom.hom ▷ 𝟙_ T.Modules), MonoidalCategory.rightUnitor_naturality,
      Category.assoc]
  have hpq : (MonoidalClosed.pre α.inv.hom).app M₂.obj ≫
      (MonoidalClosed.pre α.hom.hom).app M₂.obj = 𝟙 (L₁.obj ⟶[T.Modules] M₂.obj) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hα1, MonoidalClosed.pre_id, NatTrans.id_app]
  have hqp : (MonoidalClosed.pre α.hom.hom).app M₂.obj ≫
      (MonoidalClosed.pre α.inv.hom).app M₂.obj = 𝟙 (L₂.obj ⟶[T.Modules] M₂.obj) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hα2, MonoidalClosed.pre_id, NatTrans.id_app]
  have hDTI : (d ⊗ₘ β.hom.hom) ≫ (TauCeti.dualTensorIhom L₂.obj).app M₂.obj =
      (TauCeti.dualTensorIhom L₁.obj).app M₁.obj ≫
        (ihom L₁.obj).map β.hom.hom ≫
        (MonoidalClosed.pre α.inv.hom).app M₂.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev]
    rw [MonoidalCategory.whisker_exchange_assoc]
    rw [show (L₁.obj ◁ (ihom L₁.obj).map β.hom.hom) ≫ (ihom.ev L₁.obj).app M₂.obj =
        (ihom.ev L₁.obj).app M₁.obj ≫ β.hom.hom from by simp]
    rw [← Category.assoc (L₂.obj ◁ _), MonoidalCategory.whisker_exchange_assoc]
    rw [TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev_assoc]
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
    dsimp [d]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev]
    rw [MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.associator_inv_naturality_left_assoc]
    rw [MonoidalCategory.associator_inv_naturality_right_assoc]
    rw [MonoidalCategory.whisker_exchange_assoc]
    rw [← MonoidalCategory.leftUnitor_naturality β.hom.hom]
    rw [MonoidalCategory.whisker_exchange_assoc]
  have hDTI_inv : inv ((TauCeti.dualTensorIhom L₁.obj).app M₁.obj) ≫ (d ⊗ₘ β.hom.hom) =
      (ihom L₁.obj).map β.hom.hom ≫
        (MonoidalClosed.pre α.inv.hom).app M₂.obj ≫
        inv ((TauCeti.dualTensorIhom L₂.obj).app M₂.obj) := by
    have h1 := congrArg (fun k => inv ((TauCeti.dualTensorIhom L₁.obj).app M₁.obj) ≫ k ≫
      inv ((TauCeti.dualTensorIhom L₂.obj).app M₂.obj)) hDTI
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.inv_hom_id_assoc] using h1
  rw [sectionOfFLFHom_def, sectionOfFLFHom_def]
  simp only [Category.assoc]
  rw [show (β_ L₁.dual.obj M₁.obj).hom ≫ (β.hom.hom ⊗ₘ d) =
      (d ⊗ₘ β.hom.hom) ≫ (β_ L₂.dual.obj M₂.obj).hom from
    (BraidedCategory.braiding_naturality d β.hom.hom).symm]
  rw [← Category.assoc (inv ((TauCeti.dualTensorIhom L₁.obj).app M₁.obj)), hDTI_inv]
  rw [Category.assoc, Category.assoc]
  rw [← Category.assoc (MonoidalClosed.curry' b₁), hcurry, Category.assoc]
  rw [← Category.assoc ((MonoidalClosed.pre α.hom.hom).app M₂.obj), hqp, Category.id_comp]

end HodgeAtoms.Stack

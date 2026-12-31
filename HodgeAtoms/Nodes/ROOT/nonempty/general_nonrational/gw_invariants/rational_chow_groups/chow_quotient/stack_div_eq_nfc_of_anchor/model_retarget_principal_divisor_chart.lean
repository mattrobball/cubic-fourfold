module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

private theorem fwdIsoHom {K K' : Type u} [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K))) (Y : StackOver (Spec (CommRingCat.of K')))
    (W : IntegralClosedSubstack X) (W' : IntegralClosedSubstack Y)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (D₁ : IntegralClosedSubstack ν.source) (D₂ : IntegralClosedSubstack νY.source)
    (U : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U) ν.source.X)
    (hΦmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D₁.W.toStack.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T
        ((((ClosedSubstack.inclusionOver ν.source D₁.W).left.vcomp Φ).app T).toFunctor.obj w))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (ClosedSubstack.inclusionOver ν.source D₁.W).left p₁).obj T) :
    let A₁ := (ClosedSubstack.inclusionOver ν.source D₁.W).left
    let A₂ := (ClosedSubstack.inclusionOver νY.source D₂.W).left
    let ΦD : StackInGroupoids.Hom D₁.W.toStack D₂.W.toStack :=
      D₂.W.lift (A₁.vcomp Φ) hΦmem
    let hΦDcomp : ΦD.vcomp A₂ = A₁.vcomp Φ :=
      ClosedSubstack.lift_comp_inclusion D₂.W (A₁.vcomp Φ) hΦmem
    let fwd : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁).StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A₂ (p₁.vcomp Φ)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₁ p₁ ≫ ΦD)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A₁ p₁)
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₁ p₁) ΦD A₂ ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₁ p₁)
            (eqToIso hΦDcomp) ≪≫
          (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₁ p₁) A₁ Φ).symm ≪≫
          Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso A₁ p₁) Φ ≪≫
          Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A₁ p₁) p₁ Φ)
    ((fwd.app T).toFunctor.obj x).iso.hom = (Φ.app T).toFunctor.map x.iso.hom := by
  intro A₁ A₂ ΦD hΦDcomp fwd
  let fst₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₁ p₁
  let snd₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A₁ p₁
  let efwd : (fst₁ ≫ ΦD) ≫ A₂ ≅ snd₁ ≫ (p₁.vcomp Φ) :=
    Bicategory.associator fst₁ ΦD A₂ ≪≫
      Bicategory.whiskerLeftIso fst₁ (eqToIso hΦDcomp) ≪≫
      (Bicategory.associator fst₁ A₁ Φ).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso A₁ p₁) Φ ≪≫
      Bicategory.associator snd₁ p₁ Φ
  have probe1 : ((α_ fst₁ ΦD A₂).hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    erw [Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
    rfl
  have probe2 : ((fst₁ ◁ᵢ eqToIso hΦDcomp).hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    erw [Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Cat.whiskerLeft_app, Pseudofunctor.StrongTrans.eqToHom_as_app, Cat.eqToHom_app]
    erw [eqToHom_refl]
    · rfl
    · exact hΦDcomp
  have probe3 : (((α_ fst₁ A₁ Φ).symm).hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    erw [Iso.symm_hom, Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app]
    rfl
  have probe5 : ((α_ snd₁ p₁ Φ).hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    erw [Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
    rfl
  change (efwd.hom.as.app T).toNatTrans.app x = (Φ.app T).toFunctor.map x.iso.hom
  simp only [efwd, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app]
  rw [probe1]
  erw [probe2]
  erw [Iso.trans_hom, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  rw [probe3, probe5]
  erw [Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Cat.whiskerRight_app, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

private theorem hbwdIsoHom {K K' : Type u} [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K))) (Y : StackOver (Spec (CommRingCat.of K')))
    (W : IntegralClosedSubstack X) (W' : IntegralClosedSubstack Y)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (Ψ : StackInGroupoids.Hom νY.source.X ν.source.X)
    (mΦΨ : Pseudofunctor.StrongTrans.Modification (Φ.vcomp Ψ)
      (Pseudofunctor.StrongTrans.id ν.source.X.toSchPseudofunctor))
    (D₁ : IntegralClosedSubstack ν.source) (D₂ : IntegralClosedSubstack νY.source)
    (U : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U) ν.source.X)
    (hΨmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D₂.W.toStack.toSchPseudofunctor.obj T),
      D₁.W.objects.prop T
        ((((ClosedSubstack.inclusionOver νY.source D₂.W).left.vcomp Ψ).app T).toFunctor.obj w))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (ClosedSubstack.inclusionOver νY.source D₂.W).left (p₁.vcomp Φ)).obj T) :
    let A₁ := (ClosedSubstack.inclusionOver ν.source D₁.W).left
    let A₂ := (ClosedSubstack.inclusionOver νY.source D₂.W).left
    let isoS1 : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (s : ν.source.X.toSchPseudofunctor.obj T),
        (Ψ.app T).toFunctor.obj ((Φ.app T).toFunctor.obj s) ≅ s :=
      fun T s => @asIso _ _ _ _ ((mΦΨ.app T).toNatTrans.app s) (IsGroupoid.all_isIso _)
    let ΨD : StackInGroupoids.Hom D₂.W.toStack D₁.W.toStack :=
      D₁.W.lift (A₂.vcomp Ψ) hΨmem
    let hΨDcomp : ΨD.vcomp A₁ = A₂.vcomp Ψ :=
      ClosedSubstack.lift_comp_inclusion D₁.W (A₂.vcomp Ψ) hΨmem
    let hρ : p₁ ≫ 𝟙 ν.source.X.toSchPseudofunctor ≅ p₁ :=
      @CategoryTheory.Bicategory.rightUnitor (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack U).toSchPseudofunctor ν.source.X.toSchPseudofunctor p₁
    let isoΦΨ' : Φ ≫ Ψ ≅ 𝟙 ν.source.X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk
        (NatIso.ofComponents (fun s => isoS1 T s) (fun f =>
          (mΦΨ.app T).toNatTrans.naturality f))) (fun f => mΦΨ.naturality f)
    let fst₂ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₂ (p₁.vcomp Φ)
    let snd₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A₂ (p₁.vcomp Φ)
    let ebwd : (fst₂ ≫ ΨD) ≫ A₁ ≅ snd₂ ≫ p₁ :=
      Bicategory.associator fst₂ ΨD A₁ ≪≫
        Bicategory.whiskerLeftIso fst₂ (eqToIso hΨDcomp) ≪≫
        (Bicategory.associator fst₂ A₂ Ψ).symm ≪≫
        Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso A₂ (p₁.vcomp Φ)) Ψ ≪≫
        Bicategory.associator snd₂ (p₁.vcomp Φ) Ψ ≪≫
        Bicategory.whiskerLeftIso snd₂
          ((@CategoryTheory.Bicategory.associator _ _ (schemeStack U).toSchPseudofunctor
              ν.source.X.toSchPseudofunctor νY.source.X.toSchPseudofunctor
              ν.source.X.toSchPseudofunctor p₁ Φ Ψ) ≪≫
            Bicategory.whiskerLeftIso p₁ isoΦΨ' ≪≫ hρ)
    let bwd : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)).StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A₁ p₁ (fst₂ ≫ ΨD) snd₂ ebwd
    ((bwd.app T).toFunctor.obj y).iso.hom =
      (Ψ.app T).toFunctor.map y.iso.hom ≫ (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom := by
  intro A₁ A₂ isoS1 ΨD hΨDcomp hρ isoΦΨ' fst₂ snd₂ ebwd bwd
  have probe1 : ((α_ fst₂ ΨD A₁).hom.as.app T).toNatTrans.app y = 𝟙 _ := by
    erw [Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
    rfl
  have probe2 : ((fst₂ ◁ᵢ eqToIso hΨDcomp).hom.as.app T).toNatTrans.app y = 𝟙 _ := by
    erw [Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Cat.whiskerLeft_app, Pseudofunctor.StrongTrans.eqToHom_as_app, Cat.eqToHom_app]
    erw [eqToHom_refl]
    · rfl
    · exact hΨDcomp
  have probe3 : (((α_ fst₂ A₂ Ψ).symm).hom.as.app T).toNatTrans.app y = 𝟙 _ := by
    erw [Iso.symm_hom, Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app]
    rfl
  have probe5 : ((α_ snd₂ (p₁.vcomp Φ) Ψ).hom.as.app T).toNatTrans.app y = 𝟙 _ := by
    erw [Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app]
    rfl
  have probe6b : ((isoΦΨ').hom.as.app T).toNatTrans.app
      ((p₁.app T).toFunctor.obj ((snd₂.app T).toFunctor.obj y)) =
      (isoS1 T ((p₁.app T).toFunctor.obj ((snd₂.app T).toFunctor.obj y))).hom := rfl
  have probe6c : (hρ.hom.as.app T).toNatTrans.app ((snd₂.app T).toFunctor.obj y) = 𝟙 _ := by
    simp only [hρ]
    erw [Pseudofunctor.StrongTrans.rightUnitor_hom_as_app, Cat.rightUnitor_hom_app]
    rfl
  have probe6 : ((snd₂ ◁ᵢ ((@CategoryTheory.Bicategory.associator _ _
      (schemeStack U).toSchPseudofunctor ν.source.X.toSchPseudofunctor
      νY.source.X.toSchPseudofunctor ν.source.X.toSchPseudofunctor p₁ Φ Ψ) ≪≫
      Bicategory.whiskerLeftIso p₁ isoΦΨ' ≪≫ hρ)).hom.as.app T).toNatTrans.app y =
      (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom := by
    erw [Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Cat.whiskerLeft_app, Iso.trans_hom, Iso.trans_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Cat.whiskerLeft_app]
    erw [probe6b, probe6c, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  change (ebwd.hom.as.app T).toNatTrans.app y =
    (Ψ.app T).toFunctor.map y.iso.hom ≫ (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom
  simp only [ebwd, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app]
  rw [probe1]
  erw [probe2]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  rw [probe3, probe5]
  erw [probe6]
  erw [Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Cat.whiskerRight_app, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

/-- Transport of a divisor chart along an equivalence of normalization sources: if
`p₁ : h_U ⟶ S₁` is a representable étale surjective chart with a closed-immersion divisor
chart `j : Z ⟶ U` over `D₁` and generic point `z`, and `Φ : S₁ ⟶ S₂`, `Ψ : S₂ ⟶ S₁` are
inverse up to modification with `D₂` matched to `D₁` by `Ψ` on objects, then
`p₁.vcomp Φ` is a representable étale surjective chart of `S₂` with the same divisor chart
`(Z, j, z)` over `D₂`. -/
@[blueprint "stack_div_anchor_model_retarget_chart"]
theorem stackDivAnchorModelRetargetChart {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (W : IntegralClosedSubstack X)
    (W' : IntegralClosedSubstack Y)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (Ψ : StackInGroupoids.Hom νY.source.X ν.source.X)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _)))
    (D₁ : IntegralClosedSubstack ν.source)
    (D₂ : IntegralClosedSubstack νY.source)
    (hD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : νY.source.X.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T s ↔
        D₁.W.objects.prop T ((Ψ.app T).toFunctor.obj s))
    (U : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U) ν.source.X)
    (hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
    (Z : Scheme.{u}) (j : Z ⟶ U) (hClosed : AlgebraicGeometry.IsClosedImmersion j)
    (e₁ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver ν.source D₁.W).left p₁))
    (hCompat₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (φ : (schemeStack Z).toSchPseudofunctor.obj T),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.inclusionOver ν.source D₁.W).left p₁).app T).toFunctor.obj
            ((e₁.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j)
    (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C) :
    IsRepresentableWith (HoldsViaSome @Etale) (p₁.vcomp Φ) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (p₁.vcomp Φ) ∧
    ∃ e₂ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (ClosedSubstack.inclusionOver νY.source D₂.W).left (p₁.vcomp Φ)),
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver νY.source D₂.W).left (p₁.vcomp Φ)).app T).toFunctor.obj
              ((e₂.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j := by
  obtain ⟨mΦΨ⟩ := hΦΨ
  obtain ⟨mΨΦ⟩ := hΨΦ
  -- Component isomorphisms of the modifications at objects.
  let isoS1 : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : ν.source.X.toSchPseudofunctor.obj T),
      ((Ψ.app T).toFunctor.obj ((Φ.app T).toFunctor.obj s)) ≅ s := fun T s =>
    @asIso _ _ _ _ ((mΦΨ.app T).toNatTrans.app s) (IsGroupoid.all_isIso _)
  let isoS2 : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : νY.source.X.toSchPseudofunctor.obj T),
      ((Φ.app T).toFunctor.obj ((Ψ.app T).toFunctor.obj s)) ≅ s := fun T s =>
    @asIso _ _ _ _ ((mΨΦ.app T).toNatTrans.app s) (IsGroupoid.all_isIso _)
  -- Each component of `Φ` is an equivalence, with quasi-inverse the component of `Ψ`.
  haveI : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((Φ.app T).toFunctor).IsEquivalence := fun T =>
    Functor.IsEquivalence.mk' (Ψ.app T).toFunctor
      (NatIso.ofComponents (fun s => isoS1 T s) (fun f =>
        (mΦΨ.app T).toNatTrans.naturality f)).symm
      (NatIso.ofComponents (fun s => isoS2 T s) (fun f =>
        (mΨΦ.app T).toNatTrans.naturality f))
  -- The equivalence of sources assembled from `Φ`, `Ψ` and the two modifications.
  let eΦ : Bicategory.Equivalence ν.source.X.toSchPseudofunctor
      νY.source.X.toSchPseudofunctor :=
    Φ.equivalenceOfIsEquivalence
  have heΦ : eΦ.hom = Φ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom Φ
  have hEt : IsRepresentableWith (HoldsViaSome @Etale) (p₁.vcomp Φ) := by
    have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) eΦ p₁).mp hEt₁
    rwa [heΦ] at h
  have hSurj : IsRepresentableWith (HoldsViaSome @Surjective) (p₁.vcomp Φ) := by
    have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective) eΦ p₁).mp hSurj₁
    rwa [heΦ] at h
  -- The two closed-substack inclusions.
  let A₁ := (ClosedSubstack.inclusionOver ν.source D₁.W).left
  let A₂ := (ClosedSubstack.inclusionOver νY.source D₂.W).left
  -- `Φ` sends objects of `D₁` into `D₂`, by the matching hypothesis and iso-closure.
  have hΦmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D₁.W.toStack.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T (((A₁.vcomp Φ).app T).toFunctor.obj w) := by
    intro T w
    haveI : D₁.W.objects.IsClosedUnderIsomorphisms := D₁.W.isClosedUnderIsomorphisms
    have h1 : D₁.W.objects.prop T ((Ψ.app T).toFunctor.obj ((Φ.app T).toFunctor.obj w.obj)) :=
      ObjectProperty.IsClosedUnderIsomorphisms.of_iso (isoS1 T w.obj).symm w.property
    exact (hD T ((Φ.app T).toFunctor.obj w.obj)).mpr h1
  -- `Ψ` sends objects of `D₂` into `D₁`, directly by the matching hypothesis.
  have hΨmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : D₂.W.toStack.toSchPseudofunctor.obj T),
      D₁.W.objects.prop T (((A₂.vcomp Ψ).app T).toFunctor.obj w) := by
    intro T w
    exact (hD T w.obj).mp w.property
  -- The restrictions of `Φ` and `Ψ` to the divisors.
  let ΦD : StackInGroupoids.Hom D₁.W.toStack D₂.W.toStack :=
    D₂.W.lift (A₁.vcomp Φ) hΦmem
  let ΨD : StackInGroupoids.Hom D₂.W.toStack D₁.W.toStack :=
    D₁.W.lift (A₂.vcomp Ψ) hΨmem
  have hΦDcomp : ΦD.vcomp A₂ = A₁.vcomp Φ :=
    ClosedSubstack.lift_comp_inclusion D₂.W (A₁.vcomp Φ) hΦmem
  have hΨDcomp : ΨD.vcomp A₁ = A₂.vcomp Ψ :=
    ClosedSubstack.lift_comp_inclusion D₁.W (A₂.vcomp Ψ) hΨmem
  -- Projections of the two fibre products.
  let fst₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₁ p₁
  let snd₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A₁ p₁
  let fst₂ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A₂ (p₁.vcomp Φ)
  let snd₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A₂ (p₁.vcomp Φ)
  -- The modification iso for the forward map, from `hΦDcomp` and the fibre-product 2-cell.
  let efwd : (fst₁ ≫ ΦD) ≫ A₂ ≅ snd₁ ≫ (p₁.vcomp Φ) :=
    Bicategory.associator fst₁ ΦD A₂ ≪≫
      Bicategory.whiskerLeftIso fst₁ (eqToIso hΦDcomp) ≪≫
      (Bicategory.associator fst₁ A₁ Φ).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso A₁ p₁) Φ ≪≫
      Bicategory.associator snd₁ p₁ Φ
  -- The modification iso for the backward map.
  let hρ : p₁ ≫ 𝟙 ν.source.X.toSchPseudofunctor ≅ p₁ :=
    @CategoryTheory.Bicategory.rightUnitor (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack U).toSchPseudofunctor ν.source.X.toSchPseudofunctor p₁
  let isoΦΨ' : Φ ≫ Ψ ≅ 𝟙 ν.source.X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk
      (NatIso.ofComponents (fun s => isoS1 T s) (fun f =>
        (mΦΨ.app T).toNatTrans.naturality f))) (fun f => mΦΨ.naturality f)
  let ebwd : (fst₂ ≫ ΨD) ≫ A₁ ≅ snd₂ ≫ p₁ :=
    Bicategory.associator fst₂ ΨD A₁ ≪≫
      Bicategory.whiskerLeftIso fst₂ (eqToIso hΨDcomp) ≪≫
      (Bicategory.associator fst₂ A₂ Ψ).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso A₂ (p₁.vcomp Φ)) Ψ ≪≫
      Bicategory.associator snd₂ (p₁.vcomp Φ) Ψ ≪≫
      Bicategory.whiskerLeftIso snd₂
        ((@CategoryTheory.Bicategory.associator _ _ (schemeStack U).toSchPseudofunctor
            ν.source.X.toSchPseudofunctor νY.source.X.toSchPseudofunctor
            ν.source.X.toSchPseudofunctor p₁ Φ Ψ) ≪≫
          Bicategory.whiskerLeftIso p₁ isoΦΨ' ≪≫ hρ)
  let fwd : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A₂ (p₁.vcomp Φ) (fst₁ ≫ ΦD) snd₁ efwd
  let bwd : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A₁ p₁ (fst₂ ≫ ΨD) snd₂ ebwd
  -- The `D₁`-component of the unit: `ΨD ΦD d ≅ d` from the `ΨΦ` modification.
  let isoD1 : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁).obj T),
      ((ΨD.app T).toFunctor.obj ((ΦD.app T).toFunctor.obj x.fst)) ≅ x.fst := fun T x =>
    ObjectProperty.isoMk (D₁.W.objects.prop T) (isoS1 T x.fst.obj)
  -- The `D₂`-component of the counit: `ΦD ΨD e ≅ e`, conjugated so the fibre-product
  -- structure isos match (the plain `ΦΨ` modification component does not).
  let isoD2 : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)).obj T),
      ((ΦD.app T).toFunctor.obj ((ΨD.app T).toFunctor.obj y.fst)) ≅ y.fst := fun T y =>
    ObjectProperty.isoMk (D₂.W.objects.prop T)
      (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).mapIso y.iso ≪≫
        (Φ.app T).toFunctor.mapIso (isoS1 T ((p₁.app T).toFunctor.obj y.snd)) ≪≫ y.iso.symm)
  have hfwd_iso : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁).obj T),
      ((fwd.app T).toFunctor.obj x).iso.hom = (Φ.app T).toFunctor.map x.iso.hom :=
    fun T x => fwdIsoHom X Y W W' ν νY Φ D₁ D₂ U p₁ hΦmem T x
  have hbwd_iso : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)).obj T),
      ((bwd.app T).toFunctor.obj y).iso.hom =
        (Ψ.app T).toFunctor.map y.iso.hom ≫
          (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom :=
    fun T y => hbwdIsoHom X Y W W' ν νY Φ Ψ mΦΨ D₁ D₂ U p₁ hΨmem T y
  have hfwd_snd : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁).obj T),
      ((fwd.app T).toFunctor.obj x).snd = x.snd := fun T x => rfl
  have hbwd_snd : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)).obj T),
      ((bwd.app T).toFunctor.obj y).snd = y.snd := fun T y => rfl
  have hFPequiv : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((fwd.app T).toFunctor).IsEquivalence := by
    intro T
    apply Functor.IsEquivalence.mk' (bwd.app T).toFunctor
    · refine NatIso.ofComponents (fun x => ?_) ?_
      · refine CategoricalPullback.mkIso (x := x)
          (y := ((fwd.app T).toFunctor ⋙ (bwd.app T).toFunctor).obj x)
          (isoD1 T x).symm (Iso.refl _) ?_
        change (A₁.app T).toFunctor.map (isoD1 T x).symm.hom ≫
            ((bwd.app T).toFunctor.obj ((fwd.app T).toFunctor.obj x)).iso.hom =
          x.iso.hom ≫ (p₁.app T).toFunctor.map (𝟙 x.snd)
        rw [hbwd_iso T ((fwd.app T).toFunctor.obj x), hfwd_iso T x]
        change (isoS1 T x.fst.obj).inv ≫
            ((Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map x.iso.hom) ≫
              (isoS1 T ((p₁.app T).toFunctor.obj x.snd)).hom) =
          x.iso.hom ≫ (p₁.app T).toFunctor.map (𝟙 x.snd)
        have hnat : (Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map x.iso.hom) ≫
              (isoS1 T ((p₁.app T).toFunctor.obj x.snd)).hom =
            (isoS1 T x.fst.obj).hom ≫ x.iso.hom :=
          (mΦΨ.app T).toNatTrans.naturality x.iso.hom
        erw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
          CategoryTheory.Functor.map_id, Category.comp_id]
      · intro x y φ
        apply CategoricalPullback.hom_ext
        · change φ.fst ≫ (isoD1 T y).inv =
            (isoD1 T x).inv ≫ ((ΨD.app T).toFunctor.map ((ΦD.app T).toFunctor.map φ.fst))
          have hnatD : ((ΨD.app T).toFunctor.map ((ΦD.app T).toFunctor.map φ.fst)) ≫
                (isoD1 T y).hom =
              (isoD1 T x).hom ≫ φ.fst := by
            haveI : ((A₁.app T).toFunctor).Faithful :=
              inferInstanceAs (((D₁.W.objects.prop T).ι).Faithful)
            apply CategoryTheory.Functor.Faithful.map_injective (F := (A₁.app T).toFunctor)
            erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            change (Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map ((A₁.app T).toFunctor.map φ.fst)) ≫
                (isoS1 T y.fst.obj).hom =
              (isoS1 T x.fst.obj).hom ≫ (A₁.app T).toFunctor.map φ.fst
            exact (mΦΨ.app T).toNatTrans.naturality _
          have key : (isoD1 T x).hom ≫ (φ.fst ≫ (isoD1 T y).inv) =
              (isoD1 T x).hom ≫ ((isoD1 T x).inv ≫
                ((ΨD.app T).toFunctor.map ((ΦD.app T).toFunctor.map φ.fst))) := by
            erw [← Category.assoc, ← hnatD, Category.assoc, Iso.hom_inv_id, Category.comp_id,
              ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          have key' := congrArg (fun f => (isoD1 T x).inv ≫ f) key
          erw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
            ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at key'
          exact key'
        · change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd
          simp
    · refine NatIso.ofComponents (fun y => ?_) ?_
      · refine CategoricalPullback.mkIso (x := ((bwd.app T).toFunctor ⋙ (fwd.app T).toFunctor).obj y)
          (y := y) (isoD2 T y) (Iso.refl _) ?_
        change (A₂.app T).toFunctor.map (isoD2 T y).hom ≫ y.iso.hom =
          ((fwd.app T).toFunctor.obj ((bwd.app T).toFunctor.obj y)).iso.hom ≫
            ((p₁.vcomp Φ).app T).toFunctor.map (𝟙 y.snd)
        rw [hfwd_iso T ((bwd.app T).toFunctor.obj y), hbwd_iso T y]
        change (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom ≫
              (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom ≫
                y.iso.inv) ≫ y.iso.hom =
            (Φ.app T).toFunctor.map ((Ψ.app T).toFunctor.map y.iso.hom ≫
              (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom) ≫
              ((p₁.vcomp Φ).app T).toFunctor.map (𝟙 y.snd)
        erw [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id, Functor.comp_map,
          ← Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · intro y y' ψ
        apply CategoricalPullback.hom_ext
        · haveI : ((A₂.app T).toFunctor).Faithful :=
            inferInstanceAs (((D₂.W.objects.prop T).ι).Faithful)
          change ((ΦD.app T).toFunctor.map ((ΨD.app T).toFunctor.map ψ.fst)) ≫ (isoD2 T y').hom =
            (isoD2 T y).hom ≫ ψ.fst
          apply CategoryTheory.Functor.Faithful.map_injective (F := (A₂.app T).toFunctor)
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          change ((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map ((A₂.app T).toFunctor.map ψ.fst) ≫
              (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y'.iso.hom ≫
                (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom ≫
                  y'.iso.inv) =
            (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom ≫
              (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom ≫
                y.iso.inv) ≫ ((A₂.app T).toFunctor.map ψ.fst)
          have hψw : ((A₂.app T).toFunctor.map ψ.fst) ≫ y'.iso.hom =
              y.iso.hom ≫ (Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd) := ψ.w
          have hnat1 : (Ψ.app T).toFunctor.map
                ((Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd)) ≫
                (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom =
              (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom ≫
                (p₁.app T).toFunctor.map ψ.snd :=
            (mΦΨ.app T).toNatTrans.naturality ((p₁.app T).toFunctor.map ψ.snd)
          have hw2 : y.iso.inv ≫ ((A₂.app T).toFunctor.map ψ.fst) =
              (Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd) ≫ y'.iso.inv := by
            erw [← cancel_epi y.iso.hom, ← cancel_mono y'.iso.hom, ← Category.assoc,
              Iso.hom_inv_id, Category.id_comp, ← Category.assoc, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]
            exact hψw
          calc ((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map ((A₂.app T).toFunctor.map ψ.fst) ≫
                (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y'.iso.hom ≫
                  (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom ≫
                    y'.iso.inv)
              = ((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map
                  (((A₂.app T).toFunctor.map ψ.fst) ≫ y'.iso.hom) ≫
                  (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom ≫
                    y'.iso.inv := by
                erw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
            _ = ((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map
                  (y.iso.hom ≫ (Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd)) ≫
                  (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom ≫
                    y'.iso.inv := by
                erw [hψw]
                rfl
            _ = ((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom ≫
                  (Φ.app T).toFunctor.map
                    ((Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map
                      ((p₁.app T).toFunctor.map ψ.snd)) ≫
                      (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom) ≫ y'.iso.inv := by
                erw [CategoryTheory.Functor.map_comp, ← Category.assoc,
                  CategoryTheory.Functor.comp_map (Ψ.app T).toFunctor (Φ.app T).toFunctor
                    ((Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd)),
                  CategoryTheory.Category.assoc (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom)
                    ((Φ.app T).toFunctor.map ((Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd))))
                    ((Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom),
                  ← CategoryTheory.Functor.map_comp (Φ.app T).toFunctor
                    ((Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd)))
                    ((isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom),
                  CategoryTheory.Category.assoc (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom)
                    ((Φ.app T).toFunctor.map (((Ψ.app T).toFunctor.map ((Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd))) ≫
                      (isoS1 T ((p₁.app T).toFunctor.obj y'.snd)).hom)) y'.iso.inv]
            _ = ((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom ≫
                  (Φ.app T).toFunctor.map
                    ((isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom ≫
                      (p₁.app T).toFunctor.map ψ.snd) ≫ y'.iso.inv := by
                erw [hnat1]
                rfl
            _ = (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom ≫
                  (Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom ≫
                    y.iso.inv) ≫ ((A₂.app T).toFunctor.map ψ.fst) := by
                erw [CategoryTheory.Functor.map_comp,
                  CategoryTheory.Category.assoc
                    ((Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom)
                    ((Φ.app T).toFunctor.map ((p₁.app T).toFunctor.map ψ.snd)) y'.iso.inv,
                  ← hw2, ← Category.assoc, ← Category.assoc,
                  CategoryTheory.Category.assoc
                    (((Ψ.app T).toFunctor ⋙ (Φ.app T).toFunctor).map y.iso.hom)
                    ((Φ.app T).toFunctor.map (isoS1 T ((p₁.app T).toFunctor.obj y.snd)).hom)
                    y.iso.inv]
        · change ψ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.snd
          simp
  haveI := hFPequiv
  let eFP : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₁ p₁)
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} A₂ (p₁.vcomp Φ)) :=
    fwd.equivalenceOfIsEquivalence
  have heFP : eFP.hom = fwd :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom fwd
  refine ⟨hEt, hSurj, e₁.trans eFP, ?_⟩
  intro T φ
  exact hCompat₁ T φ

end HodgeAtoms.Stack

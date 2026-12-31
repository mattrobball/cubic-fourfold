module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.AlgebraicGeometry.Geometrically.Integral

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open scoped Pseudofunctor.StrongTrans

universe w


/-- Composition of the descended cotangent comparisons over two successive squares of ringed
topoi with pasting coherences: the descended comparison of the pasted square is the comparison
of total pullbacks by the pasted source morphism followed by the pullback along the second
source morphism of the first descended comparison followed by the second descended comparison.
The pasted square isomorphism and the pasted cotangent base change are required to paste from
the factors via the comparison `c` and the `(p1, p2)` comparison via `sigmaP`. -/
@[blueprint "relative_dm_cotangent_descended_map_comp"]
theorem ringedToposCotangentDescendedMap_comp
    {C₁ C₂ C₃ : Type w} [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
    {D₁ D₂ D₃ : Type w} [SmallCategory D₁] [SmallCategory D₂] [SmallCategory D₃]
    {E₁ E₂ E₃ : Type w} [SmallCategory E₁] [SmallCategory E₂] [SmallCategory E₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    {M₁ : GrothendieckTopology E₁} {M₂ : GrothendieckTopology E₂} {M₃ : GrothendieckTopology E₃}
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}} {R₃ : Sheaf J₃ CommRingCat.{w}}
    {B₁ : Sheaf K₁ CommRingCat.{w}} {B₂ : Sheaf K₂ CommRingCat.{w}} {B₃ : Sheaf K₃ CommRingCat.{w}}
    {T₁ : Sheaf M₁ CommRingCat.{w}} {T₂ : Sheaf M₂ CommRingCat.{w}} {T₃ : Sheaf M₃ CommRingCat.{w}}
    (ε₁ : RingedToposMorphism R₁ B₁) (ε₂ : RingedToposMorphism R₂ B₂) (ε₃ : RingedToposMorphism R₃ B₃)
    (η₁ : RingedToposMorphism R₁ R₂) (η₂ : RingedToposMorphism R₂ R₃)
    (ηPa : RingedToposMorphism R₁ R₃)
    (p₁ : RingedToposMorphism B₁ B₂) (p₂ : RingedToposMorphism B₂ B₃)
    (pPa : RingedToposMorphism B₁ B₃)
    (q₁ : RingedToposMorphism T₁ T₂) (q₂ : RingedToposMorphism T₂ T₃)
    (qPa : RingedToposMorphism T₁ T₃)
    (F₁ : RingedToposMorphism T₁ B₁) (F₂ : RingedToposMorphism T₂ B₂) (F₃ : RingedToposMorphism T₃ B₃)
    (e₁ : RingedToposMorphism.Iso (ε₁.comp p₁) (η₁.comp ε₂))
    (e₂ : RingedToposMorphism.Iso (ε₂.comp p₂) (η₂.comp ε₃))
    (ePa : RingedToposMorphism.Iso (ε₁.comp pPa) (ηPa.comp ε₃))
    (d₁ : RingedToposMorphism.Iso (F₁.comp p₁) (q₁.comp F₂))
    (d₂ : RingedToposMorphism.Iso (F₂.comp p₂) (q₂.comp F₃))
    (dPa : RingedToposMorphism.Iso (F₁.comp pPa) (qPa.comp F₃))
    (α : RingedToposMorphism.Iso ηPa (η₁.comp η₂))
    (σP : RingedToposMorphism.Iso pPa (p₁.comp p₂))
    (σQ : RingedToposMorphism.Iso qPa (q₁.comp q₂))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₃))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₃))]
    [(modulePullback R₁ R₂ η₁).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₂ η₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₂ R₃ η₂).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₂ R₃ η₂).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₁ R₃ ηPa).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₃ ηPa).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R₁ R₃ (η₁.comp η₂)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R₃ (η₁.comp η₂)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (hPastE : ringedToposDerivedPullbackSquareIso ε₁ ε₃ ηPa pPa ePa =
      (Functor.isoWhiskerRight
        (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{w} α ≪≫
          CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} η₁ η₂)
        (ringedToposTotalLeftPullback R₃ B₃ ε₃)) ≪≫
      (Functor.associator (ringedToposTotalLeftPullback R₁ R₂ η₁)
        (ringedToposTotalLeftPullback R₂ R₃ η₂) (ringedToposTotalLeftPullback R₃ B₃ ε₃)) ≪≫
      (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R₁ R₂ η₁)
        (ringedToposDerivedPullbackSquareIso ε₂ ε₃ η₂ p₂ e₂)) ≪≫
      (Functor.associator (ringedToposTotalLeftPullback R₁ R₂ η₁)
        (ringedToposTotalLeftPullback R₂ B₂ ε₂) (ringedToposTotalLeftPullback B₂ B₃ p₂)).symm ≪≫
      (Functor.isoWhiskerRight (ringedToposDerivedPullbackSquareIso ε₁ ε₂ η₁ p₁ e₁)
        (ringedToposTotalLeftPullback B₂ B₃ p₂)) ≪≫
      (Functor.associator (ringedToposTotalLeftPullback R₁ B₁ ε₁)
        (ringedToposTotalLeftPullback B₁ B₂ p₁) (ringedToposTotalLeftPullback B₂ B₃ p₂)) ≪≫
      (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R₁ B₁ ε₁)
        (ringedToposPastedPullbackComp p₁ p₂ pPa σP)))
    (hPastF : ringedToposCotangentBaseChange F₁ F₃ qPa pPa dPa =
      (ringedToposPastedPullbackComp p₁ p₂ pPa σP).inv.app
        (ringedToposCotangentComplex.{w} F₁) ≫
      (ringedToposTotalLeftPullback B₂ B₃ p₂).map
        (ringedToposCotangentBaseChange F₁ F₂ q₁ p₁ d₁) ≫
      ringedToposCotangentBaseChange F₂ F₃ q₂ p₂ d₂) :
    let lhs := ringedToposCotangentDescendedMap ε₁ ε₃ ηPa pPa qPa F₁ F₃ ePa dPa
    let mid := (ringedToposTotalLeftPullback R₂ R₃ η₂).map
      (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)
    let c : ringedToposTotalLeftPullback R₁ R₃ ηPa ≅
        (ringedToposTotalLeftPullback R₁ R₂ η₁ ⋙ ringedToposTotalLeftPullback R₂ R₃ η₂) :=
      CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{w} α ≪≫
        CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} η₁ η₂
    lhs = c.hom.app ((unboundedTotalDirectImage ε₁).obj (ringedToposCotangentComplex.{w} F₁)) ≫
      mid ≫ ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂ := by
  dsimp only
  set A₁ := (derivedPullbackDirectImageAdjunction.{w} R₁ B₁ ε₁).derivedAdj with hA₁
  set A₂ := (derivedPullbackDirectImageAdjunction.{w} R₂ B₂ ε₂).derivedAdj with hA₂
  set A₃ := (derivedPullbackDirectImageAdjunction.{w} R₃ B₃ ε₃).derivedAdj with hA₃
  set K₁ := ringedToposCotangentComplex.{w} F₁ with hK₁
  set K₂ := ringedToposCotangentComplex.{w} F₂ with hK₂
  set K₃ := ringedToposCotangentComplex.{w} F₃ with hK₃
  set L := (unboundedTotalDirectImage ε₁).obj K₁ with hL
  set θ₁ := ringedToposDerivedPullbackSquareIso.{w} ε₁ ε₂ η₁ p₁ e₁ with hθ₁
  set θ₂ := ringedToposDerivedPullbackSquareIso.{w} ε₂ ε₃ η₂ p₂ e₂ with hθ₂
  set θPa := ringedToposDerivedPullbackSquareIso.{w} ε₁ ε₃ ηPa pPa ePa with hθPa
  set γ₁ := ringedToposCotangentBaseChange.{w} F₁ F₂ q₁ p₁ d₁ with hγ₁
  set γ₂ := ringedToposCotangentBaseChange.{w} F₂ F₃ q₂ p₂ d₂ with hγ₂
  set γPa := ringedToposCotangentBaseChange.{w} F₁ F₃ qPa pPa dPa with hγPa
  set pastedP := ringedToposPastedPullbackComp p₁ p₂ pPa σP with hpastedP
  set c : ringedToposTotalLeftPullback R₁ R₃ ηPa ≅
      (ringedToposTotalLeftPullback R₁ R₂ η₁ ⋙ ringedToposTotalLeftPullback R₂ R₃ η₂) :=
    CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{w} α ≪≫
      CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} η₁ η₂ with hc
  have hdescPa : ringedToposCotangentDescendedMap ε₁ ε₃ ηPa pPa qPa F₁ F₃ ePa dPa =
      A₃.homEquiv ((ringedToposTotalLeftPullback R₁ R₃ ηPa).obj L) K₃
        (θPa.hom.app L ≫ (ringedToposTotalLeftPullback B₁ B₃ pPa).map (A₁.counit.app K₁) ≫
          γPa) := by
    unfold ringedToposCotangentDescendedMap
    dsimp only [hθPa, hγPa, hL, hK₁, hK₃, hA₁, hA₃]
  have hdesc₁ : (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁) =
      A₂.homEquiv ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) K₂
        (θ₁.hom.app L ≫ (ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁) ≫
          γ₁) := by
    unfold ringedToposCotangentDescendedMap
    dsimp only [hθ₁, hγ₁, hL, hK₁, hK₂, hA₁, hA₂]
  have hdesc₂ : (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂) =
      A₃.homEquiv ((ringedToposTotalLeftPullback R₂ R₃ η₂).obj
        ((unboundedTotalDirectImage ε₂).obj K₂)) K₃
        (θ₂.hom.app ((unboundedTotalDirectImage ε₂).obj K₂) ≫
          (ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫ γ₂) := by
    unfold ringedToposCotangentDescendedMap
    dsimp only [hθ₂, hγ₂, hK₂, hK₃, hA₂, hA₃]
  have hsymmPa : (A₃.homEquiv ((ringedToposTotalLeftPullback R₁ R₃ ηPa).obj L) K₃).symm
        (ringedToposCotangentDescendedMap ε₁ ε₃ ηPa pPa qPa F₁ F₃ ePa dPa) =
      θPa.hom.app L ≫ (ringedToposTotalLeftPullback B₁ B₃ pPa).map (A₁.counit.app K₁) ≫
        γPa := by
    rw [hdescPa]; exact Equiv.symm_apply_apply _ _
  have hsymm₁ : (A₂.homEquiv ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) K₂).symm
        (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁) =
      θ₁.hom.app L ≫ (ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁) ≫ γ₁ := by
    rw [hdesc₁]; exact Equiv.symm_apply_apply _ _
  have hsymm₂ : (A₃.homEquiv ((ringedToposTotalLeftPullback R₂ R₃ η₂).obj
        ((unboundedTotalDirectImage ε₂).obj K₂)) K₃).symm
        (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂) =
      θ₂.hom.app ((unboundedTotalDirectImage ε₂).obj K₂) ≫
        (ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫ γ₂ := by
    rw [hdesc₂]; exact Equiv.symm_apply_apply _ _
  have hkey : (A₃.homEquiv ((ringedToposTotalLeftPullback R₁ R₃ ηPa).obj L) K₃).symm
        (c.hom.app L ≫ (ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁) ≫ (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂)) =
      θPa.hom.app L ≫ (ringedToposTotalLeftPullback B₁ B₃ pPa).map (A₁.counit.app K₁) ≫
        γPa := by
    have hmate₁ : (ringedToposTotalLeftPullback R₂ B₂ ε₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁) ≫ A₂.counit.app K₂ =
        θ₁.hom.app L ≫ (ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁) ≫
          γ₁ := by
      rw [← hsymm₁]
      exact (Adjunction.homEquiv_counit A₂ _ _ _).symm
    have hmate₂ : (ringedToposTotalLeftPullback R₃ B₃ ε₃).map (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂) ≫ A₃.counit.app K₃ =
        θ₂.hom.app ((unboundedTotalDirectImage ε₂).obj K₂) ≫ (ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫
          γ₂ := by
      rw [← hsymm₂]
      exact (Adjunction.homEquiv_counit A₃ _ _ _).symm
    have hnat₂' : (ringedToposTotalLeftPullback R₃ B₃ ε₃).map
          ((ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)) ≫ θ₂.hom.app ((unboundedTotalDirectImage ε₂).obj K₂) =
        θ₂.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) ≫ (ringedToposTotalLeftPullback B₂ B₃ p₂).map
          ((ringedToposTotalLeftPullback R₂ B₂ ε₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)) := by
      have h := θ₂.hom.naturality (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)
      simpa only [Functor.comp_map] using h
    have hnatP' : pastedP.hom.app ((ringedToposTotalLeftPullback R₁ B₁ ε₁).obj L) ≫
          (ringedToposTotalLeftPullback B₁ B₃ pPa).map (A₁.counit.app K₁) =
        (ringedToposTotalLeftPullback B₂ B₃ p₂).map
          ((ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁)) ≫
          pastedP.hom.app (ringedToposCotangentComplex.{w} F₁) := by
      have h := pastedP.hom.naturality (A₁.counit.app K₁)
      simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using h.symm
    have hθ : θPa.hom.app L =
        (ringedToposTotalLeftPullback R₃ B₃ ε₃).map (c.hom.app L) ≫
          θ₂.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) ≫
          (ringedToposTotalLeftPullback B₂ B₃ p₂).map (θ₁.hom.app L) ≫
          pastedP.hom.app ((ringedToposTotalLeftPullback R₁ B₁ ε₁).obj L) := by
      have hrest : (((ringedToposTotalLeftPullback R₁ R₂ η₁).associator
              (ringedToposTotalLeftPullback R₂ R₃ η₂)
              (ringedToposTotalLeftPullback R₃ B₃ ε₃)) ≪≫
            ((ringedToposTotalLeftPullback R₁ R₂ η₁).isoWhiskerLeft θ₂) ≪≫
            (((ringedToposTotalLeftPullback R₁ R₂ η₁).associator
              (ringedToposTotalLeftPullback R₂ B₂ ε₂)
              (ringedToposTotalLeftPullback B₂ B₃ p₂)).symm) ≪≫
            (Functor.isoWhiskerRight θ₁ (ringedToposTotalLeftPullback B₂ B₃ p₂)) ≪≫
            ((ringedToposTotalLeftPullback R₁ B₁ ε₁).associator
              (ringedToposTotalLeftPullback B₁ B₂ p₁)
              (ringedToposTotalLeftPullback B₂ B₃ p₂)) ≪≫
            ((ringedToposTotalLeftPullback R₁ B₁ ε₁).isoWhiskerLeft pastedP)).hom.app L =
          θ₂.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) ≫
            (ringedToposTotalLeftPullback B₂ B₃ p₂).map (θ₁.hom.app L) ≫
            pastedP.hom.app ((ringedToposTotalLeftPullback R₁ B₁ ε₁).obj L) := by
        repeat rw [Iso.trans_hom, NatTrans.comp_app]
        rw [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
          Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
          Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
        repeat rw [Functor.associator_hom_app]
        rw [Iso.symm_hom, Functor.associator_inv_app]
        simp only [Category.comp_id, Category.id_comp, Category.assoc]
      have hstep : θPa.hom.app L =
          (Functor.isoWhiskerRight
            (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{w} α ≪≫
              CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} η₁ η₂)
            (ringedToposTotalLeftPullback R₃ B₃ ε₃)).hom.app L ≫
          (((ringedToposTotalLeftPullback R₁ R₂ η₁).associator
            (ringedToposTotalLeftPullback R₂ R₃ η₂)
            (ringedToposTotalLeftPullback R₃ B₃ ε₃)) ≪≫
          ((ringedToposTotalLeftPullback R₁ R₂ η₁).isoWhiskerLeft θ₂) ≪≫
          (((ringedToposTotalLeftPullback R₁ R₂ η₁).associator
            (ringedToposTotalLeftPullback R₂ B₂ ε₂)
            (ringedToposTotalLeftPullback B₂ B₃ p₂)).symm) ≪≫
          (Functor.isoWhiskerRight θ₁ (ringedToposTotalLeftPullback B₂ B₃ p₂)) ≪≫
          ((ringedToposTotalLeftPullback R₁ B₁ ε₁).associator
            (ringedToposTotalLeftPullback B₁ B₂ p₁)
            (ringedToposTotalLeftPullback B₂ B₃ p₂)) ≪≫
          ((ringedToposTotalLeftPullback R₁ B₁ ε₁).isoWhiskerLeft pastedP)).hom.app L := by
        rw [hPastE, Iso.trans_hom, NatTrans.comp_app]
        congr
      rw [hstep, hrest, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
      erw [← hc]
      congr
    calc (A₃.homEquiv ((ringedToposTotalLeftPullback R₁ R₃ ηPa).obj L) K₃).symm
          (c.hom.app L ≫ (ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁) ≫ (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂))
        = (ringedToposTotalLeftPullback R₃ B₃ ε₃).map
            (c.hom.app L ≫ (ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁) ≫ (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂)) ≫
            A₃.counit.app K₃ :=
          Adjunction.homEquiv_counit A₃ _ _ _
      _ = (ringedToposTotalLeftPullback R₃ B₃ ε₃).map (c.hom.app L) ≫
            (ringedToposTotalLeftPullback R₃ B₃ ε₃).map
              ((ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)) ≫
            ((ringedToposTotalLeftPullback R₃ B₃ ε₃).map (ringedToposCotangentDescendedMap ε₂ ε₃ η₂ p₂ q₂ F₂ F₃ e₂ d₂) ≫ A₃.counit.app K₃) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = (ringedToposTotalLeftPullback R₃ B₃ ε₃).map (c.hom.app L) ≫
            (ringedToposTotalLeftPullback R₃ B₃ ε₃).map
              ((ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)) ≫
            θ₂.hom.app ((unboundedTotalDirectImage ε₂).obj K₂) ≫
            (ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫ γ₂ := by
          rw [hmate₂]
      _ = (ringedToposTotalLeftPullback R₃ B₃ ε₃).map (c.hom.app L) ≫
            θ₂.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) ≫
            ((ringedToposTotalLeftPullback B₂ B₃ p₂).map
              ((ringedToposTotalLeftPullback R₂ B₂ ε₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)) ≫
              (ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫ γ₂) := by
          rw [← Category.assoc
            ((ringedToposTotalLeftPullback R₃ B₃ ε₃).map
              ((ringedToposTotalLeftPullback R₂ R₃ η₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)))
            (θ₂.hom.app ((unboundedTotalDirectImage ε₂).obj K₂))
            ((ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫ γ₂),
            hnat₂',
            Category.assoc (θ₂.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L))
              ((ringedToposTotalLeftPullback B₂ B₃ p₂).map
                ((ringedToposTotalLeftPullback R₂ B₂ ε₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)))
              ((ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂) ≫ γ₂)]
      _ = (ringedToposTotalLeftPullback R₃ B₃ ε₃).map (c.hom.app L) ≫
            θ₂.hom.app ((ringedToposTotalLeftPullback R₁ R₂ η₁).obj L) ≫
            (ringedToposTotalLeftPullback B₂ B₃ p₂).map (θ₁.hom.app L) ≫
            ((ringedToposTotalLeftPullback B₂ B₃ p₂).map
              ((ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁)) ≫
              (ringedToposTotalLeftPullback B₂ B₃ p₂).map γ₁) ≫ γ₂ := by
          rw [← Category.assoc
            ((ringedToposTotalLeftPullback B₂ B₃ p₂).map
              ((ringedToposTotalLeftPullback R₂ B₂ ε₂).map (ringedToposCotangentDescendedMap ε₁ ε₂ η₁ p₁ q₁ F₁ F₂ e₁ d₁)))
            ((ringedToposTotalLeftPullback B₂ B₃ p₂).map (A₂.counit.app K₂)) γ₂,
            ← Functor.map_comp, hmate₁, Functor.map_comp, Functor.map_comp]
          simp only [Category.assoc]
      _ = θPa.hom.app L ≫
            (ringedToposTotalLeftPullback B₁ B₃ pPa).map (A₁.counit.app K₁) ≫ γPa := by
          rw [hθ, hPastF]
          simp only [Category.assoc]
          erw [← Category.assoc (pastedP.hom.app ((ringedToposTotalLeftPullback R₁ B₁ ε₁).obj L))
              ((ringedToposTotalLeftPullback B₁ B₃ pPa).map (A₁.counit.app K₁))
              (pastedP.inv.app (ringedToposCotangentComplex.{w} F₁) ≫
                (ringedToposTotalLeftPullback B₂ B₃ p₂).map γ₁ ≫ γ₂),
            hnatP',
            ← Category.assoc
              ((ringedToposTotalLeftPullback B₂ B₃ p₂).map
                ((ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁)) ≫
                pastedP.hom.app (ringedToposCotangentComplex.{w} F₁))
              (pastedP.inv.app (ringedToposCotangentComplex.{w} F₁))
              ((ringedToposTotalLeftPullback B₂ B₃ p₂).map γ₁ ≫ γ₂),
            Category.assoc
              ((ringedToposTotalLeftPullback B₂ B₃ p₂).map
                ((ringedToposTotalLeftPullback B₁ B₂ p₁).map (A₁.counit.app K₁)))
              (pastedP.hom.app (ringedToposCotangentComplex.{w} F₁))
              (pastedP.inv.app (ringedToposCotangentComplex.{w} F₁)),
            Iso.hom_inv_id_app]
          simp only [Functor.comp_obj]
          erw [Category.comp_id]
  apply (A₃.homEquiv ((ringedToposTotalLeftPullback R₁ R₃ ηPa).obj L) K₃).symm.injective
  rw [hsymmPa, hkey]

end HodgeAtoms.Stack

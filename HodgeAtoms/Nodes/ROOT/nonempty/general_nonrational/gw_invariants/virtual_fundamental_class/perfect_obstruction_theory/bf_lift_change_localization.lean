module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent.api.ofRingedTopos_eq_unboundedTotalDirectImage_obj
import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Adjunction.Unique
import StacksFrontier.CategoryTheory.Functor.Derived.LimitDerivedHomUnitColimCompIsoConjugateFac
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique


public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

universe w

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
  (unboundedTotalDirectImage)

section ChangeLocalizationHelpers

/-- A comparison equivalence between two derived-category localizations of the same abelian
category, together with its compatibility isomorphism on the homotopy-category localizations. -/
private structure DerivedLocComparison {M : Type*} [Category* M] [Abelian M]
    (h₀ h₁ : HasDerivedCategory M) where
  equiv : @DerivedCategory M _ _ h₀ ≌ @DerivedCategory M _ _ h₁
  eQh : (@DerivedCategory.Qh M _ _ h₀) ⋙ equiv.functor ≅ (@DerivedCategory.Qh M _ _ h₁)

/-- The identity comparison for a single derived-category localization. -/
private def DerivedLocComparison.refl {M : Type*} [Category* M] [Abelian M]
    (h : HasDerivedCategory M) : DerivedLocComparison h h where
  equiv := CategoryTheory.Equivalence.refl
  eQh := Functor.rightUnitor _

/-- The canonical localization comparison induced by `CategoryTheory.Localization.uniq`. -/
private def DerivedLocComparison.uniq {M : Type*} [Category* M] [Abelian M]
    (h₀ h₁ : HasDerivedCategory M) : DerivedLocComparison h₀ h₁ where
  equiv :=
    letI := h₀
    letI := h₁
    CategoryTheory.Localization.uniq
      (@DerivedCategory.Qh M _ _ h₀) (@DerivedCategory.Qh M _ _ h₁)
      (HomotopyCategory.quasiIso M (ComplexShape.up ℤ))
  eQh :=
    letI := h₀
    letI := h₁
    CategoryTheory.Localization.compUniqFunctor
      (@DerivedCategory.Qh M _ _ h₀) (@DerivedCategory.Qh M _ _ h₁)
      (HomotopyCategory.quasiIso M (ComplexShape.up ℤ))

/-- Compatibility of a localization comparison with the cochain localization functors `Q`. -/
private def DerivedLocComparison.eQ {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) :
    (@DerivedCategory.Q M _ _ h₀) ⋙ Φ.equiv.functor ≅ (@DerivedCategory.Q M _ _ h₁) :=
  letI := h₀
  letI := h₁
  Functor.isoWhiskerRight (@DerivedCategory.quotientCompQhIso M _ _ h₀).symm Φ.equiv.functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.quotient M (ComplexShape.up ℤ)) Φ.eQh ≪≫
    @DerivedCategory.quotientCompQhIso M _ _ h₁

/-- The functor of a derived-category localization comparison is additive. -/
private theorem DerivedLocComparison.functor_additive {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) :
    letI := h₀
    letI := h₁
    Φ.equiv.functor.Additive := by
  letI := h₀
  letI := h₁
  let W := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
  rw [CategoryTheory.Localization.functor_additive_iff (@DerivedCategory.Qh M _ _ h₀) W]
  exact Functor.additive_of_iso Φ.eQh.symm

/-- The shift-commutation structure on a derived-category localization comparison. -/
private def DerivedLocComparison.commShift {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) :
    letI := h₀
    letI := h₁
    Φ.equiv.functor.CommShift ℤ := by
  letI := h₀
  letI := h₁
  letI : CategoryTheory.Localization.Lifting (@DerivedCategory.Qh M _ _ h₀)
      (HomotopyCategory.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Qh M _ _ h₁) Φ.equiv.functor := ⟨Φ.eQh⟩
  exact Functor.commShiftOfLocalization (@DerivedCategory.Qh M _ _ h₀)
    (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)) ℤ
    (@DerivedCategory.Qh M _ _ h₁) Φ.equiv.functor

/-- Compatibility isomorphism between the homology functors under a localization comparison. -/
private def DerivedLocComparison.homologyIso {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (n : ℤ) :
    letI := h₀
    letI := h₁
    Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ n) ≅
      (@DerivedCategory.homologyFunctor M _ _ h₀ n) := by
  letI := h₀
  letI := h₁
  let W := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
  let e₁ : (@DerivedCategory.Qh M _ _ h₀) ⋙
      (Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ n)) ≅
      HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) n :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Φ.eQh (@DerivedCategory.homologyFunctor M _ _ h₁ n) ≪≫
      @DerivedCategory.homologyFunctorFactorsh M _ _ h₁ n
  letI : CategoryTheory.Localization.Lifting (@DerivedCategory.Qh M _ _ h₀) W
      (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) n)
      (Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ n)) := ⟨e₁⟩
  letI : CategoryTheory.Localization.Lifting (@DerivedCategory.Qh M _ _ h₀) W
      (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) n)
      (@DerivedCategory.homologyFunctor M _ _ h₀ n) :=
    ⟨@DerivedCategory.homologyFunctorFactorsh M _ _ h₀ n⟩
  exact CategoryTheory.Localization.liftNatIso (@DerivedCategory.Qh M _ _ h₀) W
    (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) n)
    (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) n)
    (Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ n))
    (@DerivedCategory.homologyFunctor M _ _ h₀ n) (Iso.refl _)

/-- Compatibility of `DerivedLocComparison.homologyIso` with `DerivedCategory.homologyFunctorFactors`
on cochain complexes, and preservation of `IsLE`/`IsGE`. -/
private theorem DerivedLocComparison.homologyIso_props {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (n : ℤ) :
    letI := h₀
    letI := h₁
    (∀ K : CochainComplex M ℤ,
      (@DerivedCategory.homologyFunctor M _ _ h₁ n).map (Φ.eQ.inv.app K) ≫
        (Φ.homologyIso n).hom.app ((@DerivedCategory.Q M _ _ h₀).obj K) ≫
        (@DerivedCategory.homologyFunctorFactors M _ _ h₀ n).hom.app K =
      (@DerivedCategory.homologyFunctorFactors M _ _ h₁ n).hom.app K) ∧
    (∀ (X : @DerivedCategory M _ _ h₀),
      @DerivedCategory.IsLE M _ _ h₀ X n ↔ @DerivedCategory.IsLE M _ _ h₁ (Φ.equiv.functor.obj X) n) ∧
    (∀ (X : @DerivedCategory M _ _ h₀),
      @DerivedCategory.IsGE M _ _ h₀ X n ↔ @DerivedCategory.IsGE M _ _ h₁ (Φ.equiv.functor.obj X) n) := by
  letI := h₀
  letI := h₁
  have hQ : ∀ (m : ℤ) (K : CochainComplex M ℤ),
      (@DerivedCategory.homologyFunctor M _ _ h₁ m).map (Φ.eQ.inv.app K) ≫
        (Φ.homologyIso m).hom.app ((@DerivedCategory.Q M _ _ h₀).obj K) ≫
        (@DerivedCategory.homologyFunctorFactors M _ _ h₀ m).hom.app K =
      (@DerivedCategory.homologyFunctorFactors M _ _ h₁ m).hom.app K := by
    intro m K
    let W := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
    let e₁ : (@DerivedCategory.Qh M _ _ h₀) ⋙
        (Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ m)) ≅
        HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) m :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight Φ.eQh (@DerivedCategory.homologyFunctor M _ _ h₁ m) ≪≫
        @DerivedCategory.homologyFunctorFactorsh M _ _ h₁ m
    letI : CategoryTheory.Localization.Lifting (@DerivedCategory.Qh M _ _ h₀) W
        (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) m)
        (Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ m)) := ⟨e₁⟩
    letI : CategoryTheory.Localization.Lifting (@DerivedCategory.Qh M _ _ h₀) W
        (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) m)
        (@DerivedCategory.homologyFunctor M _ _ h₀ m) :=
      ⟨@DerivedCategory.homologyFunctorFactorsh M _ _ h₀ m⟩
    have hfac := CategoryTheory.Localization.liftNatTrans_app (@DerivedCategory.Qh M _ _ h₀) W
      (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) m)
      (HomotopyCategory.homologyFunctor M (ComplexShape.up ℤ) m)
      (Φ.equiv.functor ⋙ (@DerivedCategory.homologyFunctor M _ _ h₁ m))
      (@DerivedCategory.homologyFunctor M _ _ h₀ m) (𝟙 _)
      ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K)
    change (Φ.homologyIso m).hom.app ((@DerivedCategory.Qh M _ _ h₀).obj
        ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K)) =
      e₁.hom.app ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K) ≫ 𝟙 _ ≫
        (@DerivedCategory.homologyFunctorFactorsh M _ _ h₀ m).inv.app
          ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K) at hfac
    have hnat := (Φ.homologyIso m).hom.naturality ((@DerivedCategory.quotientCompQhIso M _ _ h₀).inv.app K)
    have hfac' : (Φ.homologyIso m).hom.app ((@DerivedCategory.Q M _ _ h₀).obj K) ≫
        (@DerivedCategory.homologyFunctorFactors M _ _ h₀ m).hom.app K =
      (@DerivedCategory.homologyFunctor M _ _ h₁ m).map (Φ.eQ.hom.app K) ≫
        (@DerivedCategory.homologyFunctorFactors M _ _ h₁ m).hom.app K := by
      dsimp only [DerivedLocComparison.eQ, Iso.trans_hom, Iso.symm_hom,
        Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
        NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Category.id_comp, Category.comp_id]
      simp only [Functor.map_comp, Category.assoc]
      have hF0 : (@DerivedCategory.homologyFunctorFactors M _ _ h₀ m).hom.app K =
          (@DerivedCategory.homologyFunctor M _ _ h₀ m).map
            ((@DerivedCategory.quotientCompQhIso M _ _ h₀).inv.app K) ≫
          (@DerivedCategory.homologyFunctorFactorsh M _ _ h₀ m).hom.app
            ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K) ≫
          (HomotopyCategory.homologyFunctorFactors M (ComplexShape.up ℤ) m).hom.app K := by
        rw [@DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj M _ _ h₀ K m]
        simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      have hF1 : (@DerivedCategory.homologyFunctorFactors M _ _ h₁ m).hom.app K =
          (@DerivedCategory.homologyFunctor M _ _ h₁ m).map
            ((@DerivedCategory.quotientCompQhIso M _ _ h₁).inv.app K) ≫
          (@DerivedCategory.homologyFunctorFactorsh M _ _ h₁ m).hom.app
            ((HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K) ≫
          (HomotopyCategory.homologyFunctorFactors M (ComplexShape.up ℤ) m).hom.app K := by
        rw [@DerivedCategory.homologyFunctorFactorsh_hom_app_quotient_obj M _ _ h₁ K m]
        simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      rw [hF0, hF1, ← Category.assoc ((Φ.homologyIso m).hom.app _), ← hnat, Category.assoc]
      dsimp only [Functor.comp_obj]
      rw [reassoc_of% hfac]
      dsimp only [e₁, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
        Functor.associator_inv_app, Functor.associator_hom_app, NatTrans.comp_app,
        Functor.whiskerRight_app, Functor.comp_obj, Functor.comp_map]
      simp only [Functor.comp_obj, Category.id_comp, Category.comp_id, Iso.inv_hom_id_app_assoc,
        Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id]
    rw [hfac', ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨hQ n, ?_, ?_⟩
  · intro X
    rw [@DerivedCategory.isLE_iff M _ _ h₀, @DerivedCategory.isLE_iff M _ _ h₁]
    constructor <;> intro h i hi
    · exact (h i hi).of_iso ((Φ.homologyIso i).app X)
    · exact (h i hi).of_iso ((Φ.homologyIso i).app X).symm
  · intro X
    rw [@DerivedCategory.isGE_iff M _ _ h₀, @DerivedCategory.isGE_iff M _ _ h₁]
    constructor <;> intro h i hi
    · exact (h i hi).of_iso ((Φ.homologyIso i).app X)
    · exact (h i hi).of_iso ((Φ.homologyIso i).app X).symm

/-- Canonical isomorphism intertwining the `≥ n` truncation functors under a localization
comparison, uniquely compatible with `truncGEπ`. -/
private def DerivedLocComparison.truncGEIso {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (n : ℤ)
    (X : @DerivedCategory M _ _ h₀) :
    Φ.equiv.functor.obj (letI := h₀; (DerivedCategory.TStructure.t.truncGE n).obj X) ≅
      (letI := h₁; (DerivedCategory.TStructure.t.truncGE n).obj (Φ.equiv.functor.obj X)) := by
  let tr₀ : @DerivedCategory M _ _ h₀ ⥤ @DerivedCategory M _ _ h₀ := by
    letI := h₀; exact DerivedCategory.TStructure.t.truncGE n
  let π₀ : 𝟭 (@DerivedCategory M _ _ h₀) ⟶ tr₀ := by
    letI := h₀; exact DerivedCategory.TStructure.t.truncGEπ n
  let tr₁ : @DerivedCategory M _ _ h₁ ⥤ @DerivedCategory M _ _ h₁ := by
    letI := h₁; exact DerivedCategory.TStructure.t.truncGE n
  let π₁ : 𝟭 (@DerivedCategory M _ _ h₁) ⟶ tr₁ := by
    letI := h₁; exact DerivedCategory.TStructure.t.truncGEπ n
  change Φ.equiv.functor.obj (tr₀.obj X) ≅ tr₁.obj (Φ.equiv.functor.obj X)
  have hGE₀ : @DerivedCategory.IsGE M _ _ h₁ (Φ.equiv.functor.obj (tr₀.obj X)) n := by
    refine (Φ.homologyIso_props n).2.2 (tr₀.obj X) |>.1 ?_
    letI := h₀
    infer_instance
  have hGE₁ : @DerivedCategory.IsGE M _ _ h₀
      (Φ.equiv.inverse.obj (tr₁.obj (Φ.equiv.functor.obj X))) n := by
    rw [(Φ.homologyIso_props n).2.2]
    letI := h₁
    haveI : DerivedCategory.TStructure.t.IsGE
        ((𝟭 (DerivedCategory M)).obj (tr₁.obj (Φ.equiv.functor.obj X))) n := by
      change DerivedCategory.TStructure.t.IsGE (tr₁.obj (Φ.equiv.functor.obj X)) n
      infer_instance
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (Φ.equiv.counitIso.app (tr₁.obj (Φ.equiv.functor.obj X))).symm n
  let invMap : tr₁.obj (Φ.equiv.functor.obj X) ⟶ Φ.equiv.functor.obj (tr₀.obj X) := by
    letI := h₁
    exact DerivedCategory.TStructure.t.descTruncGE (Φ.equiv.functor.map (π₀.app X)) n
  let homAux : tr₀.obj X ⟶ Φ.equiv.inverse.obj (tr₁.obj (Φ.equiv.functor.obj X)) := by
    letI := h₀
    exact DerivedCategory.TStructure.t.descTruncGE
      (Φ.equiv.unitIso.hom.app X ≫ Φ.equiv.inverse.map (π₁.app (Φ.equiv.functor.obj X))) n
  let homMap : Φ.equiv.functor.obj (tr₀.obj X) ⟶ tr₁.obj (Φ.equiv.functor.obj X) :=
    Φ.equiv.functor.map homAux ≫ Φ.equiv.counitIso.hom.app (tr₁.obj (Φ.equiv.functor.obj X))
  have hπ_hom : Φ.equiv.functor.map (π₀.app X) ≫ homMap = π₁.app (Φ.equiv.functor.obj X) := by
    dsimp only [homMap]
    rw [← Functor.map_comp_assoc]
    have h1 : π₀.app X ≫ homAux =
        Φ.equiv.unitIso.hom.app X ≫ Φ.equiv.inverse.map (π₁.app (Φ.equiv.functor.obj X)) := by
      letI := h₀
      exact DerivedCategory.TStructure.t.π_descTruncGE
        (Φ.equiv.unitIso.hom.app X ≫ Φ.equiv.inverse.map (π₁.app (Φ.equiv.functor.obj X))) n
    have hcn := Φ.equiv.counitIso.hom.naturality (π₁.app (Φ.equiv.functor.obj X))
    dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hcn
    rw [h1, Functor.map_comp, Category.assoc, hcn, ← Category.assoc]
    dsimp only [Functor.id_obj]
    rw [Φ.equiv.functor_unitIso_comp, Category.id_comp]
  have hπ_inv : π₁.app (Φ.equiv.functor.obj X) ≫ invMap = Φ.equiv.functor.map (π₀.app X) := by
    letI := h₁
    exact DerivedCategory.TStructure.t.π_descTruncGE (Φ.equiv.functor.map (π₀.app X)) n
  refine ⟨homMap, invMap, ?_, ?_⟩
  · apply Φ.equiv.inverse.map_injective
    apply (cancel_mono (Φ.equiv.unitIso.inv.app (tr₀.obj X))).1
    apply (cancel_epi (Φ.equiv.unitIso.hom.app (tr₀.obj X))).1
    have h2 : Φ.equiv.functor.map (π₀.app X) ≫ (homMap ≫ invMap) =
        Φ.equiv.functor.map (π₀.app X) ≫ 𝟙 _ := by
      rw [← Category.assoc, hπ_hom, hπ_inv, Category.comp_id]
    have h3 := congrArg (fun u => Φ.equiv.unitIso.hom.app X ≫ Φ.equiv.inverse.map u ≫
      Φ.equiv.unitIso.inv.app (tr₀.obj X)) h2
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.assoc] at h3
    have hun := Φ.equiv.unitIso.hom.naturality (π₀.app X)
    dsimp only [Functor.comp_map, Functor.id_map] at hun
    letI := h₀
    haveI : DerivedCategory.TStructure.t.IsGE (tr₀.obj X) n := inferInstance
    haveI : DerivedCategory.TStructure.t.IsGE ((𝟭 (DerivedCategory M)).obj (tr₀.obj X)) n := by
      change DerivedCategory.TStructure.t.IsGE (tr₀.obj X) n
      infer_instance
    apply DerivedCategory.TStructure.t.from_truncGE_obj_ext
    rw [← Category.assoc, ← Category.assoc (π₀.app X), hun, Category.assoc, Category.assoc]
    dsimp only [homMap, Functor.id_obj] at h3 ⊢
    simpa only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.assoc] using h3
  · letI := h₁
    haveI : DerivedCategory.TStructure.t.IsGE (tr₁.obj (Φ.equiv.functor.obj X)) n := inferInstance
    apply DerivedCategory.TStructure.t.from_truncGE_obj_ext
    rw [← Category.assoc, hπ_inv, hπ_hom, Category.comp_id]

/-- `DerivedLocComparison.truncGEIso` intertwines the truncation projections `truncGEπ`. -/
private theorem DerivedLocComparison.truncGEπ_comp_truncGEIso {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (n : ℤ)
    (X : @DerivedCategory M _ _ h₀) :
    Φ.equiv.functor.map ((letI := h₀; (DerivedCategory.TStructure.t.truncGEπ n).app X)) ≫
        (Φ.truncGEIso n X).hom =
      (letI := h₁; (DerivedCategory.TStructure.t.truncGEπ n).app (Φ.equiv.functor.obj X)) := by
  have hGE₀ : @DerivedCategory.IsGE M _ _ h₁
      (Φ.equiv.functor.obj (letI := h₀; (DerivedCategory.TStructure.t.truncGE n).obj X)) n := by
    refine (Φ.homologyIso_props n).2.2 _ |>.1 ?_
    letI := h₀
    infer_instance
  have hinv : (letI := h₁; (DerivedCategory.TStructure.t.truncGEπ n).app (Φ.equiv.functor.obj X)) ≫
      (Φ.truncGEIso n X).inv =
    Φ.equiv.functor.map (letI := h₀; (DerivedCategory.TStructure.t.truncGEπ n).app X) := by
    letI := h₁
    exact DerivedCategory.TStructure.t.π_descTruncGE _ n
  rw [← hinv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Compatibility isomorphism on single-degree complexes `singleFunctor M n`. -/
private def DerivedLocComparison.singleIso {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (n : ℤ) (J : M) :
    letI := h₀
    letI := h₁
    Φ.equiv.functor.obj ((@DerivedCategory.singleFunctor M _ _ h₀ n).obj J) ≅
      (@DerivedCategory.singleFunctor M _ _ h₁ n).obj J :=
  Φ.eQ.app ((CochainComplex.singleFunctor M n).obj J)

/-- Compatibility isomorphism on shifted single-degree complexes `(singleFunctor M 0).obj J⟦1⟧`. -/
private def DerivedLocComparison.singleZeroShiftOneIso {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (J : M) :
    letI := h₀
    letI := h₁
    Φ.equiv.functor.obj (((@DerivedCategory.singleFunctor M _ _ h₀ 0).obj J)⟦(1 : ℤ)⟧) ≅
      ((@DerivedCategory.singleFunctor M _ _ h₁ 0).obj J)⟦(1 : ℤ)⟧ := by
  letI := h₀
  letI := h₁
  letI : Φ.equiv.functor.CommShift ℤ := Φ.commShift
  exact (Φ.equiv.functor.commShiftIso (1 : ℤ)).app
      ((@DerivedCategory.singleFunctor M _ _ h₀ 0).obj J) ≪≫
    (shiftFunctor (@DerivedCategory M _ _ h₁) (1 : ℤ)).mapIso (Φ.singleIso 0 J)

/-- `DerivedLocComparison` intertwines `singleFunctors.shiftIso 1 (-1) 0`. -/
private theorem DerivedLocComparison.singleShiftIso_comm {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (J : M) :
    letI := h₀
    letI := h₁
    Φ.equiv.functor.map
        (((@DerivedCategory.singleFunctors M _ _ h₀).shiftIso 1 (-1) 0 (by simp)).hom.app J) ≫
      (Φ.singleIso (-1) J).hom =
    (Φ.singleZeroShiftOneIso J).hom ≫
      (((@DerivedCategory.singleFunctors M _ _ h₁).shiftIso 1 (-1) 0 (by simp)).hom.app J) := by
  letI := h₀
  letI := h₁
  letI : Φ.equiv.functor.CommShift ℤ := Φ.commShift
  letI : CategoryTheory.Localization.Lifting (@DerivedCategory.Qh M _ _ h₀)
      (HomotopyCategory.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Qh M _ _ h₁) Φ.equiv.functor := ⟨Φ.eQh⟩
  let K0 := (CochainComplex.singleFunctor M 0).obj J
  let K1 := (CochainComplex.singleFunctor M (-1)).obj J
  let α : K0⟦(1 : ℤ)⟧ ⟶ K1 := ((CochainComplex.singleFunctors M).shiftIso 1 (-1) 0 (by simp)).hom.app J
  have hS0 : (((@DerivedCategory.singleFunctors M _ _ h₀).shiftIso 1 (-1) 0 (by simp)).hom.app J) =
      ((@DerivedCategory.Q M _ _ h₀).commShiftIso (1 : ℤ)).inv.app K0 ≫
        (@DerivedCategory.Q M _ _ h₀).map α := by
    simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp, α, K0, K1]
  have hS1 : (((@DerivedCategory.singleFunctors M _ _ h₁).shiftIso 1 (-1) 0 (by simp)).hom.app J) =
      ((@DerivedCategory.Q M _ _ h₁).commShiftIso (1 : ℤ)).inv.app K0 ≫
        (@DerivedCategory.Q M _ _ h₁).map α := by
    simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp, α, K0, K1]
  have hCommQ :
      ((@DerivedCategory.Q M _ _ h₀ ⋙ Φ.equiv.functor).commShiftIso (1 : ℤ)).hom.app K0 ≫
        (shiftFunctor _ (1 : ℤ)).map (Φ.eQ.hom.app K0) =
      Φ.eQ.hom.app (K0⟦(1 : ℤ)⟧) ≫ ((@DerivedCategory.Q M _ _ h₁).commShiftIso (1 : ℤ)).hom.app K0 := by
    let Y0 := (HomotopyCategory.quotient M (ComplexShape.up ℤ)).obj K0
    have hQh :
        Φ.equiv.functor.map (((@DerivedCategory.Qh M _ _ h₀).commShiftIso (1 : ℤ)).hom.app Y0) ≫
          (Φ.equiv.functor.commShiftIso (1 : ℤ)).hom.app ((@DerivedCategory.Qh M _ _ h₀).obj Y0) ≫
          (shiftFunctor (@DerivedCategory M _ _ h₁) (1 : ℤ)).map (Φ.eQh.hom.app Y0) =
        Φ.eQh.hom.app (Y0⟦(1 : ℤ)⟧) ≫ ((@DerivedCategory.Qh M _ _ h₁).commShiftIso (1 : ℤ)).hom.app Y0 := by
      have hloc := Functor.commShiftOfLocalization.iso_hom_app
        (@DerivedCategory.Qh M _ _ h₀) (HomotopyCategory.quasiIso M (ComplexShape.up ℤ))
        (@DerivedCategory.Qh M _ _ h₁) Φ.equiv.functor (1 : ℤ) Y0
      change (Φ.equiv.functor.commShiftIso (1 : ℤ)).hom.app ((@DerivedCategory.Qh M _ _ h₀).obj Y0) =
        Φ.equiv.functor.map (((@DerivedCategory.Qh M _ _ h₀).commShiftIso (1 : ℤ)).inv.app Y0) ≫
          Φ.eQh.hom.app (Y0⟦(1 : ℤ)⟧) ≫
          ((@DerivedCategory.Qh M _ _ h₁).commShiftIso (1 : ℤ)).hom.app Y0 ≫
          (shiftFunctor (@DerivedCategory M _ _ h₁) (1 : ℤ)).map (Φ.eQh.inv.app Y0) at hloc
      rw [hloc]
      simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id_app,
        Category.comp_id]
      erw [Category.comp_id]
    have hq0 := congrArg (fun η => NatTrans.app η K0) (by letI := h₀; exact NatTrans.CommShift.shift_comm (τ := (@DerivedCategory.quotientCompQhIso M _ _ h₀).inv) (1 : ℤ))
    have hq1 := congrArg (fun η => NatTrans.app η K0) (by letI := h₁; exact NatTrans.CommShift.shift_comm (τ := (@DerivedCategory.quotientCompQhIso M _ _ h₁).hom) (1 : ℤ))
    dsimp only [DerivedLocComparison.eQ, Iso.trans_hom, Iso.symm_hom,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map] at hq0 hq1 ⊢
    simp only [Functor.commShiftIso_comp_hom_app, Functor.associator_hom_app,
      Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc] at hq0 hq1 ⊢
    have hnatCS := (Φ.equiv.functor.commShiftIso (1 : ℤ)).hom.naturality
      ((@DerivedCategory.quotientCompQhIso M _ _ h₀).inv.app K0)
    dsimp only [Functor.comp_map] at hnatCS
    rw [← reassoc_of% hnatCS, ← Φ.equiv.functor.map_comp_assoc, hq0,
      Φ.equiv.functor.map_comp, Φ.equiv.functor.map_comp, Category.assoc, Category.assoc]
    rw [reassoc_of% hQh]
    have hnatQh := Φ.eQh.hom.naturality
      (((HomotopyCategory.quotient M (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).hom.app K0)
    dsimp only [Functor.comp_map] at hnatQh
    rw [reassoc_of% hnatQh, hq1]
  have hCommQ' :
      Φ.equiv.functor.map (((@DerivedCategory.Q M _ _ h₀).commShiftIso (1 : ℤ)).inv.app K0) ≫
        Φ.eQ.hom.app (K0⟦(1 : ℤ)⟧) =
      (Φ.equiv.functor.commShiftIso (1 : ℤ)).hom.app ((@DerivedCategory.Q M _ _ h₀).obj K0) ≫
        (shiftFunctor _ (1 : ℤ)).map (Φ.eQ.hom.app K0) ≫
        ((@DerivedCategory.Q M _ _ h₁).commShiftIso (1 : ℤ)).inv.app K0 := by
    apply (cancel_mono (((@DerivedCategory.Q M _ _ h₁).commShiftIso (1 : ℤ)).hom.app K0)).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [← hCommQ]
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id]
  rw [hS0, hS1, Functor.map_comp, Category.assoc]
  dsimp only [DerivedLocComparison.singleIso, DerivedLocComparison.singleZeroShiftOneIso,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  have hnat := Φ.eQ.hom.naturality α
  dsimp only [Functor.comp_map] at hnat
  rw [hnat, reassoc_of% hCommQ', Category.assoc]
  rfl

/-- `DerivedLocComparison` intertwines `homologyToSingleAddEquiv`. -/
private theorem DerivedLocComparison.homologyToSingleAddEquiv_comm {M : Type*} [Category* M] [Abelian M]
    {h₀ h₁ : HasDerivedCategory M} (Φ : DerivedLocComparison h₀ h₁) (n : ℤ)
    (X : @DerivedCategory M _ _ h₀) (hX : @DerivedCategory.IsLE M _ _ h₀ X n) (J : M)
    (u : X ⟶ (@DerivedCategory.singleFunctor M _ _ h₀ n).obj J) :
    let hX₁ : @DerivedCategory.IsLE M _ _ h₁ (Φ.equiv.functor.obj X) n :=
      (Φ.homologyIso_props n).2.1 X |>.1 hX
    (letI := h₁; homologyToSingleAddEquiv (Φ.equiv.functor.obj X) n hX₁ J
        (Φ.equiv.functor.map u ≫ (Φ.singleIso n J).hom)) =
      (Φ.homologyIso n).hom.app X ≫ (letI := h₀; homologyToSingleAddEquiv X n hX J u) := by
  intro hX₁
  change (@DerivedCategory.homologyFunctor M _ _ h₁ n).map
      (Φ.equiv.functor.map u ≫ (Φ.singleIso n J).hom) ≫
    (@DerivedCategory.singleFunctorCompHomologyFunctorIso M _ _ h₁ n).hom.app J =
    (Φ.homologyIso n).hom.app X ≫
      (@DerivedCategory.homologyFunctor M _ _ h₀ n).map u ≫
      (@DerivedCategory.singleFunctorCompHomologyFunctorIso M _ _ h₀ n).hom.app J
  rw [Functor.map_comp, Category.assoc]
  have hS : (@DerivedCategory.homologyFunctor M _ _ h₁ n).map (Φ.singleIso n J).hom ≫
      (@DerivedCategory.singleFunctorCompHomologyFunctorIso M _ _ h₁ n).hom.app J =
    (Φ.homologyIso n).hom.app ((@DerivedCategory.singleFunctor M _ _ h₀ n).obj J) ≫
      (@DerivedCategory.singleFunctorCompHomologyFunctorIso M _ _ h₀ n).hom.app J := by
    have hQ := (Φ.homologyIso_props n).1 ((CochainComplex.singleFunctor M n).obj J)
    have hQ' : (@DerivedCategory.homologyFunctor M _ _ h₁ n).map (Φ.singleIso n J).hom ≫
        (@DerivedCategory.homologyFunctorFactors M _ _ h₁ n).hom.app
          ((CochainComplex.singleFunctor M n).obj J) =
      (Φ.homologyIso n).hom.app ((@DerivedCategory.singleFunctor M _ _ h₀ n).obj J) ≫
        (@DerivedCategory.homologyFunctorFactors M _ _ h₀ n).hom.app
          ((CochainComplex.singleFunctor M n).obj J) := by
      rw [← hQ, ← Functor.map_comp_assoc]
      change (@DerivedCategory.homologyFunctor M _ _ h₁ n).map
          (Φ.eQ.hom.app _ ≫ Φ.eQ.inv.app _) ≫ _ = _
      rw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    have hC0 : (@DerivedCategory.singleFunctorCompHomologyFunctorIso M _ _ h₀ n).hom.app J =
        (@DerivedCategory.homologyFunctorFactors M _ _ h₀ n).hom.app
          ((CochainComplex.singleFunctor M n).obj J) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n J).hom := by
      letI := h₀
      simp [DerivedCategory.singleFunctorCompHomologyFunctorIso]
    have hC1 : (@DerivedCategory.singleFunctorCompHomologyFunctorIso M _ _ h₁ n).hom.app J =
        (@DerivedCategory.homologyFunctorFactors M _ _ h₁ n).hom.app
          ((CochainComplex.singleFunctor M n).obj J) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n J).hom := by
      letI := h₁
      simp [DerivedCategory.singleFunctorCompHomologyFunctorIso]
    rw [hC0, hC1, reassoc_of% hQ']
  rw [hS, ← (Φ.homologyIso n).hom.naturality_assoc u]
  rfl

/-- `DerivedLocComparison` intertwines `cotangentSquareZeroQuotientTruncation` and `truncGEπ (-1)`. -/
private theorem DerivedLocComparison.cotangentSquareZeroQuotientTruncation_comm
    {C : Type w} [SmallCategory.{w} C] {τ : GrothendieckTopology C}
    [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)
    (surj : Sheaf.IsLocallySurjective φ)
    (sq : cotangentStructureKernelSquareZero φ)
    {h₀ h₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))}
    (Φ : DerivedLocComparison h₀ h₁) :
    let K := cotangentCochainComplexOfSheafMap φ
    let J := cotangentKernelInQuotientRing φ
    Φ.equiv.functor.map
        ((letI := h₀; (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj K)) ≫
          (letI := h₀; (cotangentSquareZeroQuotientTruncation φ surj sq).hom)) ≫
      (Φ.singleZeroShiftOneIso J).hom =
    Φ.eQ.hom.app K ≫
      (letI := h₁; (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj K)) ≫
      (letI := h₁; (cotangentSquareZeroQuotientTruncation φ surj sq).hom) := by
  intro K J
  let H := (cotangentSquareZeroKernel_existsUnique φ surj sq).exists
  let e₀ := (letI := h₀; cotangentConormalTruncation_existsUnique φ J H.choose
    surj H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2).exists.choose
  have he₀ := (letI := h₀; cotangentConormalTruncation_existsUnique φ J H.choose
    surj H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2).exists.choose_spec
  let e₁ := (letI := h₁; cotangentConormalTruncation_existsUnique φ J H.choose
    surj H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2).exists.choose
  let tr₁ : @DerivedCategory _ _ _ h₁ ⥤ @DerivedCategory _ _ _ h₁ := by
    letI := h₁; exact DerivedCategory.TStructure.t.truncGE (-1)
  let π₀ := by letI := h₀; exact (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj K)
  let π₁ := by letI := h₁; exact (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj K)
  let e₁' : tr₁.obj ((@DerivedCategory.Q _ _ _ h₁).obj K) ≅
      (@DerivedCategory.singleFunctor _ _ _ h₁ (-1)).obj J :=
    tr₁.mapIso (Φ.eQ.app K).symm ≪≫
      (Φ.truncGEIso (-1) ((@DerivedCategory.Q _ _ _ h₀).obj K)).symm ≪≫
      Φ.equiv.functor.mapIso e₀ ≪≫ Φ.singleIso (-1) J
  have htr_e₁' : π₁ ≫ e₁'.hom =
      Φ.eQ.inv.app K ≫ Φ.equiv.functor.map (π₀ ≫ e₀.hom) ≫ (Φ.singleIso (-1) J).hom := by
    dsimp only [e₁', Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    have hnat1 : π₁ ≫ tr₁.map (Φ.eQ.inv.app K) =
        Φ.eQ.inv.app K ≫ (letI := h₁; (DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (Φ.equiv.functor.obj ((@DerivedCategory.Q _ _ _ h₀).obj K))) := by
      letI := h₁
      exact CategoryTheory.Triangulated.TStructure.truncGEπ_naturality _ (-1) (Φ.eQ.inv.app K)
    rw [reassoc_of% hnat1]
    have hinv : (letI := h₁; (DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (Φ.equiv.functor.obj ((@DerivedCategory.Q _ _ _ h₀).obj K))) ≫
        (Φ.truncGEIso (-1) ((@DerivedCategory.Q _ _ _ h₀).obj K)).inv =
      Φ.equiv.functor.map π₀ := by
      rw [← Φ.truncGEπ_comp_truncGEIso (-1), Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [reassoc_of% hinv, ← Functor.map_comp_assoc]
  have he₁'_eq : e₁' = e₁ := by
    apply (letI := h₁; cotangentConormalTruncation_existsUnique φ J H.choose
      surj H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2).unique
    · dsimp only
      intro V s
      obtain ⟨z, hz1, hz2⟩ := he₀ V s
      refine ⟨z, hz1, ?_⟩
      -- Show the homology map for `e₁'` equals the homology map for `e₀`!
      have hf_eq :
          K.homologyπ (-1) ≫
            (@DerivedCategory.homologyFunctorFactors _ _ _ h₁ (-1)).inv.app K ≫
            (@DerivedCategory.homologyFunctor _ _ _ h₁ (-1)).map (π₁ ≫ e₁'.hom) ≫
            (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ h₁ (-1)).hom.app J =
          K.homologyπ (-1) ≫
            (@DerivedCategory.homologyFunctorFactors _ _ _ h₀ (-1)).inv.app K ≫
            (@DerivedCategory.homologyFunctor _ _ _ h₀ (-1)).map (π₀ ≫ e₀.hom) ≫
            (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ h₀ (-1)).hom.app J := by
        rw [htr_e₁', Functor.map_comp, Functor.map_comp, Category.assoc]
        have hS : (@DerivedCategory.homologyFunctor _ _ _ h₁ (-1)).map (Φ.singleIso (-1) J).hom ≫
            (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ h₁ (-1)).hom.app J =
          (Φ.homologyIso (-1)).hom.app ((@DerivedCategory.singleFunctor _ _ _ h₀ (-1)).obj J) ≫
            (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ h₀ (-1)).hom.app J := by
          have hQ := (Φ.homologyIso_props (-1)).1 ((CochainComplex.singleFunctor _ (-1)).obj J)
          have hQ' : (@DerivedCategory.homologyFunctor _ _ _ h₁ (-1)).map (Φ.singleIso (-1) J).hom ≫
              (@DerivedCategory.homologyFunctorFactors _ _ _ h₁ (-1)).hom.app
                ((CochainComplex.singleFunctor _ (-1)).obj J) =
            (Φ.homologyIso (-1)).hom.app ((@DerivedCategory.singleFunctor _ _ _ h₀ (-1)).obj J) ≫
              (@DerivedCategory.homologyFunctorFactors _ _ _ h₀ (-1)).hom.app
                ((CochainComplex.singleFunctor _ (-1)).obj J) := by
            rw [← hQ, ← Functor.map_comp_assoc]
            change (@DerivedCategory.homologyFunctor _ _ _ h₁ (-1)).map
                (Φ.eQ.hom.app _ ≫ Φ.eQ.inv.app _) ≫ _ = _
            rw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
            rfl
          have hC0 : (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ h₀ (-1)).hom.app J =
              (@DerivedCategory.homologyFunctorFactors _ _ _ h₀ (-1)).hom.app
                ((CochainComplex.singleFunctor _ (-1)).obj J) ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) J).hom := by
            letI := h₀
            simp [DerivedCategory.singleFunctorCompHomologyFunctorIso]
          have hC1 : (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ h₁ (-1)).hom.app J =
              (@DerivedCategory.homologyFunctorFactors _ _ _ h₁ (-1)).hom.app
                ((CochainComplex.singleFunctor _ (-1)).obj J) ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) J).hom := by
            letI := h₁
            simp [DerivedCategory.singleFunctorCompHomologyFunctorIso]
          rw [hC0, hC1, reassoc_of% hQ']
        have hnatH := (Φ.homologyIso (-1)).hom.naturality (π₀ ≫ e₀.hom)
        dsimp only [Functor.comp_map] at hnatH
        rw [Category.assoc, hS, reassoc_of% hnatH]
        have hF : (@DerivedCategory.homologyFunctorFactors _ _ _ h₁ (-1)).inv.app K ≫
            (@DerivedCategory.homologyFunctor _ _ _ h₁ (-1)).map (Φ.eQ.inv.app K) ≫
            (Φ.homologyIso (-1)).hom.app ((@DerivedCategory.Q _ _ _ h₀).obj K) =
          (@DerivedCategory.homologyFunctorFactors _ _ _ h₀ (-1)).inv.app K := by
          apply (cancel_mono ((@DerivedCategory.homologyFunctorFactors _ _ _ h₀ (-1)).hom.app K)).1
          rw [Category.assoc, Category.assoc, (Φ.homologyIso_props (-1)).1 K,
            Iso.inv_hom_id_app, Iso.inv_hom_id_app]
        congr 1
        rw [reassoc_of% hF]
      rw [hf_eq]
      exact hz2
    · exact (letI := h₁; cotangentConormalTruncation_existsUnique φ J H.choose
        surj H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2).exists.choose_spec
  -- Now compose with `shiftIso.symm` using `singleShiftIso_comm`!
  have hShift := Φ.singleShiftIso_comm J
  have hShift_inv :
      Φ.equiv.functor.map
          (((@DerivedCategory.singleFunctors _ _ _ h₀).shiftIso 1 (-1) 0 (by simp)).inv.app J) ≫
        (Φ.singleZeroShiftOneIso J).hom =
      (Φ.singleIso (-1) J).hom ≫
        (((@DerivedCategory.singleFunctors _ _ _ h₁).shiftIso 1 (-1) 0 (by simp)).inv.app J) := by
    apply (cancel_mono (((@DerivedCategory.singleFunctors _ _ _ h₁).shiftIso 1 (-1) 0 (by simp)).hom.app J)).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, ← hShift,
      ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  change Φ.equiv.functor.map
      (π₀ ≫
        (e₀.hom ≫ (((@DerivedCategory.singleFunctors _ _ _ h₀).shiftIso 1 (-1) 0 (by simp)).inv.app J))) ≫
      (Φ.singleZeroShiftOneIso J).hom =
    Φ.eQ.hom.app K ≫
      π₁ ≫
      (e₁.hom ≫ (((@DerivedCategory.singleFunctors _ _ _ h₁).shiftIso 1 (-1) 0 (by simp)).inv.app J))
  rw [← Category.assoc, Functor.map_comp, Category.assoc, hShift_inv, ← he₁'_eq]
  rw [← Category.assoc _ e₁'.hom, htr_e₁']
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- Canonical comparison isomorphism intertwining `ringedToposTotalLeftPullback` across two
choices of derived-category localizations on source and target. -/
private def derivedPullbackLocIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁) :
    letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
    (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₀ hS₀) ⋙ ΦS.equiv.functor ≅
      ΦR.equiv.functor ⋙ (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁) := by
  letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
  let ModR := SheafOfModules (ringCatSheaf R)
  let ModS := SheafOfModules (ringCatSheaf S)
  let WR := HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)
  let F := Sheaf.modulePullback R S φ
  let h0 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₀ hS₀
  let h1 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁
  letI : F.Additive := h0.choose
  let mapHC := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let G0 := mapHC ⋙ (@DerivedCategory.Qh ModS _ _ hS₀)
  let G1 := mapHC ⋙ (@DerivedCategory.Qh ModS _ _ hS₁)
  letI : G0.HasLeftDerivedFunctor WR := h0.choose_spec.2
  letI : G1.HasLeftDerivedFunctor WR := h1.choose_spec.2
  let Q0 := @DerivedCategory.Qh ModR _ _ hR₀
  let Q1 := @DerivedCategory.Qh ModR _ _ hR₁
  let Gfun := Functor.id (HomotopyCategory ModR (ComplexShape.up ℤ))
  exact Stacks.CategoryTheory.Functor.totalLeftDerivedConjugateIso (G := Gfun) (G' := ΦR.equiv.functor)
    ΦS.equiv.functor Q0 Q1 WR WR G0 G1
    ((Functor.leftUnitor Q1) ≪≫ ΦR.eQh.symm)
    ((Functor.associator mapHC (@DerivedCategory.Qh ModS _ _ hS₀) ΦS.equiv.functor) ≪≫
      Functor.isoWhiskerLeft mapHC ΦS.eQh ≪≫
      (Functor.leftUnitor G1).symm)

/-- Compatibility of `derivedPullbackLocIso` with `totalLeftDerivedCounit`. -/
private theorem derivedPullbackLocIso_counit
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁)
    (X : HomotopyCategory (SheafOfModules (ringCatSheaf R)) (ComplexShape.up ℤ)) :
    letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
    let F := Sheaf.modulePullback R S φ
    let h0 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₀ hS₀
    let h1 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁
    letI : F.Additive := h0.choose
    let WR := HomotopyCategory.quasiIso (SheafOfModules (ringCatSheaf R)) (ComplexShape.up ℤ)
    let G0 := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ (@DerivedCategory.Qh _ _ _ hS₀)
    let G1 := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ (@DerivedCategory.Qh _ _ _ hS₁)
    letI : G0.HasLeftDerivedFunctor WR := h0.choose_spec.2
    letI : G1.HasLeftDerivedFunctor WR := h1.choose_spec.2
    (derivedPullbackLocIso R S φ ΦR ΦS).hom.app ((@DerivedCategory.Qh _ _ _ hR₀).obj X) ≫
      (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁).map
        (ΦR.eQh.hom.app X) ≫
      (G1.totalLeftDerivedCounit (@DerivedCategory.Qh _ _ _ hR₁) WR).app X =
    ΦS.equiv.functor.map
        ((G0.totalLeftDerivedCounit (@DerivedCategory.Qh _ _ _ hR₀) WR).app X) ≫
      ΦS.eQh.hom.app _ := by
  letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
  intro F h0 h1 WR G0 G1
  letI : F.Additive := h0.choose
  letI : G0.HasLeftDerivedFunctor WR := h0.choose_spec.2
  letI : G1.HasLeftDerivedFunctor WR := h1.choose_spec.2
  let ModR := SheafOfModules (ringCatSheaf R)
  let ModS := SheafOfModules (ringCatSheaf S)
  let mapHC := F.mapHomotopyCategory (ComplexShape.up ℤ)
  let Q0 := @DerivedCategory.Qh ModR _ _ hR₀
  let Q1 := @DerivedCategory.Qh ModR _ _ hR₁
  let Gfun := Functor.id (HomotopyCategory ModR (ComplexShape.up ℤ))
  let E := ΦS.equiv.functor
  let iso : Gfun ⋙ Q1 ≅ Q0 ⋙ ΦR.equiv.functor :=
    (Functor.leftUnitor Q1) ≪≫ ΦR.eQh.symm
  let β : G0 ⋙ E ≅ Gfun ⋙ G1 :=
    (Functor.associator mapHC (@DerivedCategory.Qh ModS _ _ hS₀) E) ≪≫
      Functor.isoWhiskerLeft mapHC ΦS.eQh ≪≫
      (Functor.leftUnitor G1).symm
  have hfac :=
    Stacks.CategoryTheory.Functor.totalLeftDerivedConjugateIso_hom_app_comp
      (G := Gfun) (G' := ΦR.equiv.functor) E Q0 Q1 WR WR G0 G1 iso β X
  have hisoinv : iso.inv.app X = ΦR.eQh.hom.app X := by
    dsimp only [iso, Iso.trans_inv, Iso.symm_inv, Functor.leftUnitor_inv_app, NatTrans.comp_app]
    simp only [Category.comp_id]
  have hβinv : β.inv.app X = ΦS.eQh.inv.app (mapHC.obj X) := by
    dsimp only [β, G1, Iso.trans_inv, Iso.symm_inv, Functor.associator_inv_app,
      Functor.isoWhiskerLeft_inv, Functor.leftUnitor_hom_app, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.comp_obj]
    exact (Category.comp_id _).trans (Category.id_comp _)
  rw [hisoinv, hβinv] at hfac
  dsimp only [Gfun, Functor.id_obj] at hfac
  let L1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁
  have hGL : (derivedPullbackLocIso R S φ ΦR ΦS).hom.app (Q0.obj X) ≫
      L1.map (ΦR.eQh.hom.app X) ≫
      (G1.totalLeftDerivedCounit Q1 WR).app X ≫
      ΦS.eQh.inv.app (mapHC.obj X) =
      E.map ((G0.totalLeftDerivedCounit Q0 WR).app X) := by
    unfold derivedPullbackLocIso
    dsimp only [L1]
    exact hfac
  dsimp only [mapHC] at hGL ⊢
  rw [← hGL]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id]

/-- Canonical comparison isomorphism intertwining `unboundedTotalDirectImage` across two
choices of derived-category localizations, the adjunction mate of `derivedPullbackLocIso`. -/
private def derivedDirectImageLocIso
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁) :
    (letI := hR₀; letI := hS₀; unboundedTotalDirectImage φ) ⋙ ΦR.equiv.functor ≅
      ΦS.equiv.functor ⋙ (letI := hR₁; letI := hS₁; unboundedTotalDirectImage φ) :=
  letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
  let L0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₀ hS₀
  let L1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁
  let R0 : @DerivedCategory _ _ _ hS₀ ⥤ @DerivedCategory _ _ _ hR₀ :=
    (letI := hR₀; letI := hS₀; unboundedTotalDirectImage φ)
  let A0 : L0 ⊣ R0 :=
    (letI := hR₀; letI := hS₀; (Sheaf.derivedPullbackDirectImageAdjunction R S φ).derivedAdj)
  let A1 : L1 ⊣ (letI := hR₁; letI := hS₁; unboundedTotalDirectImage φ) :=
    (letI := hR₁; letI := hS₁; (Sheaf.derivedPullbackDirectImageAdjunction R S φ).derivedAdj)
  let lamIso := derivedPullbackLocIso R S φ ΦR ΦS
  let R1 : @DerivedCategory _ _ _ hS₁ ⥤ @DerivedCategory _ _ _ hR₁ := by
    letI := hR₁; letI := hS₁; exact unboundedTotalDirectImage φ
  let adjLeft : (ΦR.equiv.functor ⋙ L1) ⊣ (R1 ⋙ ΦR.equiv.inverse) :=
    ΦR.equiv.toAdjunction.comp A1
  let adjRight : (L0 ⋙ ΦS.equiv.functor) ⊣ (ΦS.equiv.inverse ⋙ R0) :=
    A0.comp ΦS.equiv.toAdjunction
  let mate : R1 ⋙ ΦR.equiv.inverse ≅ ΦS.equiv.inverse ⋙ R0 :=
    CategoryTheory.conjugateIsoEquiv adjLeft adjRight lamIso
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight ΦS.equiv.unitIso _ ≪≫
    Functor.associator ΦS.equiv.functor ΦS.equiv.inverse (R0 ⋙ ΦR.equiv.functor) ≪≫
    Functor.isoWhiskerLeft ΦS.equiv.functor
      ((Functor.associator ΦS.equiv.inverse R0 ΦR.equiv.functor).symm ≪≫
        Functor.isoWhiskerRight mate.symm ΦR.equiv.functor ≪≫
        Functor.associator R1 ΦR.equiv.inverse ΦR.equiv.functor ≪≫
        Functor.isoWhiskerLeft R1 ΦR.equiv.counitIso ≪≫ Functor.rightUnitor R1)

/-- `derivedDirectImageLocIso`, the adjunction mate of `derivedPullbackLocIso`, intertwines
`homEquiv` and `counit` of the derived pullback-direct-image adjunctions. -/
private theorem derivedDirectImageLocIso_adj
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁) :
    let L0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₀ hS₀
    let L1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR₁ hS₁
    let R0 : @DerivedCategory _ _ _ hS₀ ⥤ @DerivedCategory _ _ _ hR₀ :=
      (letI := hR₀; letI := hS₀; unboundedTotalDirectImage φ)
    let A0 : L0 ⊣ R0 :=
      (letI := hR₀; letI := hS₀; (Sheaf.derivedPullbackDirectImageAdjunction R S φ).derivedAdj)
    let A1 : L1 ⊣ (letI := hR₁; letI := hS₁; unboundedTotalDirectImage φ) :=
      (letI := hR₁; letI := hS₁; (Sheaf.derivedPullbackDirectImageAdjunction R S φ).derivedAdj)
    let lamIso := derivedPullbackLocIso R S φ ΦR ΦS
    let ρIso := derivedDirectImageLocIso R S φ ΦR ΦS;
    (∀ (X : @DerivedCategory _ _ _ hR₀) (Y : @DerivedCategory _ _ _ hS₀) (f : L0.obj X ⟶ Y),
        ΦR.equiv.functor.map (A0.homEquiv X Y f) ≫ ρIso.hom.app Y =
          A1.homEquiv (ΦR.equiv.functor.obj X) (ΦS.equiv.functor.obj Y)
            (lamIso.inv.app X ≫ ΦS.equiv.functor.map f)) ∧
      (∀ (Y : @DerivedCategory _ _ _ hS₀),
        L1.map (ρIso.hom.app Y) ≫ A1.counit.app (ΦS.equiv.functor.obj Y) =
          lamIso.inv.app (R0.obj Y) ≫ ΦS.equiv.functor.map (A0.counit.app Y)) := by
  intro L0 L1 R0 A0 A1 lamIso
  let R1 : @DerivedCategory _ _ _ hS₁ ⥤ @DerivedCategory _ _ _ hR₁ := by
    letI := hR₁; letI := hS₁; exact unboundedTotalDirectImage φ
  let adjLeft : (ΦR.equiv.functor ⋙ L1) ⊣ (R1 ⋙ ΦR.equiv.inverse) :=
    ΦR.equiv.toAdjunction.comp A1
  let adjRight : (L0 ⋙ ΦS.equiv.functor) ⊣ (ΦS.equiv.inverse ⋙ R0) :=
    A0.comp ΦS.equiv.toAdjunction
  let mate : R1 ⋙ ΦR.equiv.inverse ≅ ΦS.equiv.inverse ⋙ R0 :=
    CategoryTheory.conjugateIsoEquiv adjLeft adjRight lamIso
  let ρIso : R0 ⋙ ΦR.equiv.functor ≅ ΦS.equiv.functor ⋙ R1 :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight ΦS.equiv.unitIso _ ≪≫
      Functor.associator ΦS.equiv.functor ΦS.equiv.inverse (R0 ⋙ ΦR.equiv.functor) ≪≫
      Functor.isoWhiskerLeft ΦS.equiv.functor
        ((Functor.associator ΦS.equiv.inverse R0 ΦR.equiv.functor).symm ≪≫
          Functor.isoWhiskerRight mate.symm ΦR.equiv.functor ≪≫
          Functor.associator R1 ΦR.equiv.inverse ΦR.equiv.functor ≪≫
          Functor.isoWhiskerLeft R1 ΦR.equiv.counitIso ≪≫ Functor.rightUnitor R1)
  have hcounit : ∀ (Y : @DerivedCategory _ _ _ hS₀),
      L1.map (ρIso.hom.app Y) ≫ A1.counit.app (ΦS.equiv.functor.obj Y) =
        lamIso.inv.app (R0.obj Y) ≫ ΦS.equiv.functor.map (A0.counit.app Y) := by
    intro Y
    have hcomp := CategoryTheory.conjugateEquiv_counit adjRight adjLeft lamIso.inv
      (ΦS.equiv.functor.obj Y)
    dsimp only [adjLeft, adjRight, Functor.comp_map, Functor.comp_obj] at hcomp
    simp only [Adjunction.comp_counit_app, Category.assoc] at hcomp
    change L1.map (ΦR.equiv.functor.map ((CategoryTheory.conjugateEquiv adjRight adjLeft lamIso.inv).app
          (ΦS.equiv.functor.obj Y))) ≫
        L1.map (ΦR.equiv.counitIso.hom.app (R1.obj (ΦS.equiv.functor.obj Y))) ≫
        A1.counit.app (ΦS.equiv.functor.obj Y) =
      lamIso.inv.app (R0.obj (ΦS.equiv.inverse.obj (ΦS.equiv.functor.obj Y))) ≫
        ΦS.equiv.functor.map (A0.counit.app (ΦS.equiv.inverse.obj (ΦS.equiv.functor.obj Y))) ≫
        ΦS.equiv.counitIso.hom.app (ΦS.equiv.functor.obj Y) at hcomp
    dsimp only [ρIso, Iso.trans_hom, Iso.symm_hom,
      Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.associator_hom_app, Functor.associator_inv_app,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, Functor.comp_map]
    simp only [Category.id_comp, Category.comp_id, L1.map_comp, CategoryTheory.Functor.map_id,
      Category.assoc]
    erw [L1.map_id, Category.id_comp]
    change L1.map (ΦR.equiv.functor.map (R0.map (ΦS.equiv.unitIso.hom.app Y))) ≫
      L1.map (ΦR.equiv.functor.map ((CategoryTheory.conjugateEquiv adjRight adjLeft lamIso.inv).app
        (ΦS.equiv.functor.obj Y))) ≫
      L1.map (ΦR.equiv.counitIso.hom.app (R1.obj (ΦS.equiv.functor.obj Y))) ≫
      A1.counit.app (ΦS.equiv.functor.obj Y) = _
    rw [hcomp]
    have hnatL := lamIso.inv.naturality (R0.map (ΦS.equiv.unitIso.hom.app Y))
    dsimp only [Functor.comp_map] at hnatL
    rw [reassoc_of% hnatL, ← ΦS.equiv.functor.map_comp_assoc]
    erw [A0.counit.naturality]
    dsimp only [Functor.id_map]
    rw [ΦS.equiv.functor.map_comp, Category.assoc]
    erw [ΦS.equiv.functor_unitIso_comp, Category.comp_id]
  have hhom : ∀ (X : @DerivedCategory _ _ _ hR₀) (Y : @DerivedCategory _ _ _ hS₀)
      (f : L0.obj X ⟶ Y),
      ΦR.equiv.functor.map (A0.homEquiv X Y f) ≫ ρIso.hom.app Y =
        A1.homEquiv (ΦR.equiv.functor.obj X) (ΦS.equiv.functor.obj Y)
          (lamIso.inv.app X ≫ ΦS.equiv.functor.map f) := by
    intro X Y f
    apply (A1.homEquiv (ΦR.equiv.functor.obj X) (ΦS.equiv.functor.obj Y)).symm.injective
    have hnat := lamIso.inv.naturality (A0.homEquiv X Y f)
    dsimp only [Functor.comp_map] at hnat
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, L1.map_comp, Category.assoc,
      hcounit Y, reassoc_of% hnat, ← ΦS.equiv.functor.map_comp]
    change lamIso.inv.app X ≫ ΦS.equiv.functor.map ((A0.homEquiv X Y).symm (A0.homEquiv X Y f)) = _
    rw [Equiv.symm_apply_apply]
  intro _
  exact ⟨hhom, hcounit⟩

/-- Abstract transport of `bfLiftConditions` along an additive equivalence of preadditive
categories and isomorphisms intertwining the pulled-back obstruction and the pulled-back
difference classes. -/
private theorem bfLiftConditions_transport
    {D₀ D₁ : Type*} [Category D₀] [Preadditive D₀] [Category D₁] [Preadditive D₁]
    (Φ : D₀ ≌ D₁) [Φ.functor.Additive]
    {E₀ K₀ J₀ J₀' : D₀} {E₁ K₁ J₁ J₁' : D₁} {P : Type*}
    (f₀ : E₀ ⟶ K₀) (ω₀ : K₀ ⟶ J₀')
    (torsor₀ : Nonempty P → AddTorsor (K₀ ⟶ J₀) P)
    (f₁ : E₁ ⟶ K₁) (ω₁ : K₁ ⟶ J₁')
    (torsor₁ : Nonempty P → AddTorsor (K₁ ⟶ J₁) P)
    (αE : Φ.functor.obj E₀ ≅ E₁)
    (αJ : Φ.functor.obj J₀ ≅ J₁)
    (αJ' : Φ.functor.obj J₀' ≅ J₁')
    (hω : αE.hom ≫ (f₁ ≫ ω₁) = Φ.functor.map (f₀ ≫ ω₀) ≫ αJ'.hom)
    (hd : ∀ (hne : Nonempty P) (y x : P),
      αE.hom ≫ (f₁ ≫ @VSub.vsub (K₁ ⟶ J₁) P (torsor₁ hne).toVSub y x) =
        Φ.functor.map (f₀ ≫ @VSub.vsub (K₀ ⟶ J₀) P (torsor₀ hne).toVSub y x) ≫ αJ.hom)
    (hCond : bfLiftConditions f₀ ω₀ torsor₀) :
    bfLiftConditions f₁ ω₁ torsor₁ := by
  rw [bfLiftConditions_iff] at hCond ⊢
  refine ⟨?_, ?_⟩
  · have hEq : f₁ ≫ ω₁ = 0 ↔ f₀ ≫ ω₀ = 0 := by
      constructor
      · intro h1
        have h2 : Φ.functor.map (f₀ ≫ ω₀) = 0 := by
          apply (cancel_mono αJ'.hom).1
          rw [← hω, h1, Limits.comp_zero, Limits.zero_comp]
        exact Φ.functor.map_injective (by simpa [Functor.map_zero] using h2)
      · intro h0
        apply (cancel_epi αE.hom).1
        rw [hω, h0, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    exact hEq.trans hCond.1
  · intro hne
    letI : Nonempty P := hne
    obtain ⟨action₀, hact₀⟩ := hCond.2 hne
    -- Build the additive equivalence `(E₀ ⟶ J₀) ≃+ (E₁ ⟶ J₁)`.
    let ψ : (E₀ ⟶ J₀) ≃+ (E₁ ⟶ J₁) :=
      { toFun := fun u => αE.inv ≫ Φ.functor.map u ≫ αJ.hom
        invFun := fun v => Φ.functor.preimage (αE.hom ≫ v ≫ αJ.inv)
        left_inv := fun u => by
          apply Φ.functor.map_injective
          rw [Functor.map_preimage]
          simp [Category.assoc]
        right_inv := fun v => by
          dsimp only
          rw [Functor.map_preimage]
          simp [Category.assoc]
        map_add' := fun u₁ u₂ => by
          simp [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] }
    let action₁ : AddTorsor (E₁ ⟶ J₁) P :=
      { vadd := fun v x => @VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm v) x
        vsub := fun y x => ψ (@VSub.vsub (E₀ ⟶ J₀) P action₀.toVSub y x)
        nonempty := hne
        zero_vadd := fun x => by
          change @VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm 0) x = x
          rw [map_zero]
          letI := action₀
          exact zero_vadd (E₀ ⟶ J₀) x
        add_vadd := fun v₁ v₂ x => by
          change @VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm (v₁ + v₂)) x =
            @VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm v₁)
              (@VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm v₂) x)
          rw [map_add]
          letI := action₀
          exact add_vadd (ψ.symm v₁) (ψ.symm v₂) x
        vsub_vadd' := fun y x => by
          change @VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd
            (ψ.symm (ψ (@VSub.vsub (E₀ ⟶ J₀) P action₀.toVSub y x))) x = y
          rw [ψ.symm_apply_apply]
          letI := action₀
          exact vsub_vadd y x
        vadd_vsub' := fun v x => by
          change ψ (@VSub.vsub (E₀ ⟶ J₀) P action₀.toVSub
            (@VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm v) x) x) = v
          letI := action₀
          change ψ ((ψ.symm v +ᵥ x) -ᵥ x) = v
          rw [vadd_vsub, ψ.apply_symm_apply] }
    refine ⟨action₁, ?_⟩
    intro m₁ x
    let t₁ := torsor₁ hne
    let y : P := @VAdd.vadd (K₁ ⟶ J₁) P t₁.toVAdd m₁ x
    let d₁yx : K₁ ⟶ J₁ := @VSub.vsub (K₁ ⟶ J₁) P t₁.toVSub y x
    have hm₁ : d₁yx = m₁ := @vadd_vsub (K₁ ⟶ J₁) P _ t₁ m₁ x
    let t₀ := torsor₀ hne
    let d₀yx : K₀ ⟶ J₀ := @VSub.vsub (K₀ ⟶ J₀) P t₀.toVSub y x
    have hy₀ : @VAdd.vadd (K₀ ⟶ J₀) P t₀.toVAdd d₀yx x = y :=
      @vsub_vadd (K₀ ⟶ J₀) P _ t₀ y x
    have hψ_eq : ψ (f₀ ≫ d₀yx) = f₁ ≫ m₁ := by
      change αE.inv ≫ Φ.functor.map (f₀ ≫ d₀yx) ≫ αJ.hom = f₁ ≫ m₁
      rw [← hm₁, ← hd hne y x, Iso.inv_hom_id_assoc]
    have hact := hact₀ d₀yx x
    dsimp only at hact
    have hy₀' : (letI := torsor₀ hne; d₀yx +ᵥ x) = y := hy₀
    rw [hy₀'] at hact
    change y = @VAdd.vadd (E₀ ⟶ J₀) P action₀.toVAdd (ψ.symm (f₁ ≫ m₁)) x
    rw [← hψ_eq, ψ.symm_apply_apply]
    exact hact

/-- On the identity comparison `DerivedLocComparison.refl`, `eQ.hom.app K` is the identity. -/
private theorem DerivedLocComparison.eQ_refl_hom_app {M : Type*} [Category* M] [Abelian M]
    (h : HasDerivedCategory M) (K : CochainComplex M ℤ) :
    letI := h
    (DerivedLocComparison.refl h).eQ.hom.app K = 𝟙 _ := by
  letI := h
  simp [DerivedLocComparison.eQ, DerivedLocComparison.refl]

/-- On identity localization comparisons, `derivedPullbackLocIso` has identity components. -/
private theorem derivedPullbackLocIso_refl_hom_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (hR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (hS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)))
    (X : @DerivedCategory _ _ _ hR) :
    letI := hR; letI := hS
    (derivedPullbackLocIso R S φ (DerivedLocComparison.refl hR)
      (DerivedLocComparison.refl hS)).hom.app X = 𝟙 _ := by
  letI := hR; letI := hS
  let ModR := SheafOfModules (ringCatSheaf R)
  let ModS := SheafOfModules (ringCatSheaf S)
  let WR := HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)
  let F := Sheaf.modulePullback R S φ
  let h0 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR hS
  letI : F.Additive := h0.choose
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ (@DerivedCategory.Qh ModS _ _ hS)
  letI : G.HasLeftDerivedFunctor WR := h0.choose_spec.2
  let L := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR hS
  let ε := G.totalLeftDerivedCounit (@DerivedCategory.Qh ModR _ _ hR) WR
  let α : (@DerivedCategory.Qh ModR _ _ hR) ⋙ (L ⋙ (DerivedLocComparison.refl hS).equiv.functor) ⟶
      G ⋙ (DerivedLocComparison.refl hS).equiv.functor :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε (DerivedLocComparison.refl hS).equiv.functor
  letI : (L ⋙ (DerivedLocComparison.refl hS).equiv.functor).IsLeftDerivedFunctor α WR := by
    change ((G.totalLeftDerived (@DerivedCategory.Qh ModR _ _ hR) WR) ⋙ 𝟭 _).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε (𝟭 _)) WR
    infer_instance
  let lamIso := derivedPullbackLocIso R S φ (DerivedLocComparison.refl hR)
    (DerivedLocComparison.refl hS)
  have hInvEq : lamIso.inv = (Functor.leftUnitor L).hom ≫ (Functor.rightUnitor L).inv := by
    apply (L ⋙ (DerivedLocComparison.refl hS).equiv.functor).leftDerived_ext α WR
    apply NatTrans.ext
    funext Y
    have hc := derivedPullbackLocIso_counit R S φ (DerivedLocComparison.refl hR)
      (DerivedLocComparison.refl hS) Y
    change lamIso.hom.app ((@DerivedCategory.Qh ModR _ _ hR).obj Y) ≫
        L.map (𝟙 _) ≫ ε.app Y = ε.app Y ≫ 𝟙 _ at hc
    rw [L.map_id] at hc
    erw [Category.id_comp, Category.comp_id] at hc
    have hc' := congrArg (fun u => lamIso.inv.app ((@DerivedCategory.Qh ModR _ _ hR).obj Y) ≫ u) hc
    simp only [Iso.inv_hom_id_app_assoc] at hc'
    dsimp only [α, DerivedLocComparison.refl, Functor.whiskerLeft_app, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_inv_app, Functor.comp_obj, Functor.id_obj]
    simp only [Category.id_comp, Category.comp_id]
    erw [Category.id_comp]
    exact hc'.symm
  have hInvX : lamIso.inv.app X = 𝟙 _ := by
    have h := congrArg (fun η => η.app X) hInvEq
    dsimp only [NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app] at h
    rw [Category.comp_id] at h
    exact h
  have hHomX := congrArg (fun u => lamIso.hom.app X ≫ u) hInvX
  rw [Iso.hom_inv_id_app, Category.comp_id] at hHomX
  exact hHomX.symm

/-- On identity localization comparisons, `derivedDirectImageLocIso` has identity components. -/
private theorem derivedDirectImageLocIso_refl_hom_app
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (hR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (hS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)))
    (Y : @DerivedCategory _ _ _ hS) :
    (derivedDirectImageLocIso R S φ (DerivedLocComparison.refl hR)
      (DerivedLocComparison.refl hS)).hom.app Y = 𝟙 _ := by
  letI := hR; letI := hS
  let A := (@Sheaf.derivedPullbackDirectImageAdjunction _ _ _ _ _ _ R S φ hR hS).derivedAdj
  let L := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S φ hR hS
  let R₀ := @unboundedTotalDirectImage _ _ _ _ _ _ R S φ hS hR _
  let ρ := derivedDirectImageLocIso R S φ (DerivedLocComparison.refl hR)
    (DerivedLocComparison.refl hS)
  change (ρ.hom.app Y : R₀.obj Y ⟶ R₀.obj Y) = 𝟙 (R₀.obj Y)
  apply (A.homEquiv (R₀.obj Y) Y).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, L.map_id, Category.id_comp]
  have hc := (derivedDirectImageLocIso_adj R S φ (DerivedLocComparison.refl hR)
    (DerivedLocComparison.refl hS)).2 Y
  change L.map (ρ.hom.app Y) ≫ A.counit.app Y =
    (derivedPullbackLocIso R S φ (DerivedLocComparison.refl hR)
      (DerivedLocComparison.refl hS)).inv.app (R₀.obj Y) ≫ A.counit.app Y at hc
  have hLam := derivedPullbackLocIso_refl_hom_app R S φ hR hS (R₀.obj Y)
  have hLamI : (derivedPullbackLocIso R S φ (DerivedLocComparison.refl hR)
      (DerivedLocComparison.refl hS)).inv.app (R₀.obj Y) = 𝟙 _ := by
    have h := congrArg (fun u => u ≫ (derivedPullbackLocIso R S φ (DerivedLocComparison.refl hR)
      (DerivedLocComparison.refl hS)).inv.app (R₀.obj Y)) hLam
    rw [Iso.hom_inv_id_app, Category.id_comp] at h
    exact h.symm
  rw [hc, hLamI, Category.id_comp]

/-- `derivedPullbackLocIso` intertwines `totalPullbackTwoMorphismComparison`. -/
private theorem derivedPullbackLocIso_twoIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    {f f' : Sheaf.RingedToposMorphism R S} (a : Sheaf.RingedToposMorphism.Iso f f')
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁)
    [(Sheaf.modulePullback R S f).Additive]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hS₀))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hS₁))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R S f').Additive]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hS₀))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hS₁))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (X : @DerivedCategory _ _ _ hR₀) :
    letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
    ΦS.equiv.functor.map ((@Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S f f'
        hR₀ hS₀ _ _ _ _ a).hom.app X) ≫
      (derivedPullbackLocIso R S f' ΦR ΦS).hom.app X =
    (derivedPullbackLocIso R S f ΦR ΦS).hom.app X ≫
      (@Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S f f'
        hR₁ hS₁ _ _ _ _ a).hom.app (ΦR.equiv.functor.obj X) := by
  letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁
  let ModR := SheafOfModules (ringCatSheaf R)
  let ModS := SheafOfModules (ringCatSheaf S)
  let WR := HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)
  let Gf'0 := (Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    (@DerivedCategory.Qh ModS _ _ hS₀)
  let Lf0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₀ hS₀
  let Lf'0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f' hR₀ hS₀
  let Lf1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₁ hS₁
  let Lf'1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f' hR₁ hS₁
  let εf'0 := Gf'0.totalLeftDerivedCounit (@DerivedCategory.Qh ModR _ _ hR₀) WR
  let α'0 : (@DerivedCategory.Qh ModR _ _ hR₀) ⋙ (Lf'0 ⋙ ΦS.equiv.functor) ⟶ Gf'0 ⋙ ΦS.equiv.functor :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight εf'0 ΦS.equiv.functor
  letI : (Lf'0 ⋙ ΦS.equiv.functor).IsLeftDerivedFunctor α'0 WR := by
    change ((Gf'0.totalLeftDerived (@DerivedCategory.Qh ModR _ _ hR₀) WR) ⋙ ΦS.equiv.functor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight εf'0 ΦS.equiv.functor) WR
    infer_instance
  let t0 := @Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S f f'
    hR₀ hS₀ _ _ _ _ a
  let t1 := @Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S f f'
    hR₁ hS₁ _ _ _ _ a
  let lamf := derivedPullbackLocIso R S f ΦR ΦS
  let lamf' := derivedPullbackLocIso R S f' ΦR ΦS
  have hNat :
      Functor.whiskerRight t0.hom ΦS.equiv.functor =
        lamf.hom ≫ Functor.whiskerLeft ΦR.equiv.functor t1.hom ≫ lamf'.inv := by
    apply (Lf'0 ⋙ ΦS.equiv.functor).leftDerived_ext α'0 WR
    apply NatTrans.ext
    funext Y
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    let qR := HomotopyCategory.quotient ModR (ComplexShape.up ℤ)
    let qS := HomotopyCategory.quotient ModS (ComplexShape.up ℤ)
    dsimp only [α'0, Functor.whiskerLeft_app, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Functor.comp_obj]
    simp only [Category.id_comp, Category.assoc]
    have hcf' := derivedPullbackLocIso_counit R S f' ΦR ΦS (qR.obj K)
    have hcf'_inv : lamf'.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        ΦS.equiv.functor.map (εf'0.app (qR.obj K)) =
      Lf'1.map (ΦR.eQh.hom.app (qR.obj K)) ≫
        (((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModS _ _ hS₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₁) WR).app (qR.obj K) ≫
        ΦS.eQh.inv.app _ := by
      have h := congrArg (fun u => lamf'.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        u ≫ ΦS.eQh.inv.app _) hcf'
      simp only [lamf', Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at h
      dsimp only [Functor.comp_obj] at h
      rw [Category.comp_id] at h
      exact h.symm
    rw [hcf'_inv]
    have hnat1 : Lf1.map (ΦR.eQh.hom.app (qR.obj K)) ≫
        t1.hom.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) =
      t1.hom.app (ΦR.equiv.functor.obj ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K))) ≫
        Lf'1.map (ΦR.eQh.hom.app (qR.obj K)) :=
      t1.hom.naturality (ΦR.eQh.hom.app (qR.obj K))
    rw [← reassoc_of% hnat1]
    have ht1 := @Sheaf.totalPullbackTwoMorphismComparison_hom_app_counit _ _ _ _ _ _ _ _ _ _ _ _ R S f f'
      hR₁ hS₁ _ _ _ _ a K
    have ht0 := @Sheaf.totalPullbackTwoMorphismComparison_hom_app_counit _ _ _ _ _ _ _ _ _ _ _ _ R S f f'
      hR₀ hS₀ _ _ _ _ a K
    rw [reassoc_of% ht1]
    have hcf := derivedPullbackLocIso_counit R S f ΦR ΦS (qR.obj K)
    rw [reassoc_of% hcf]
    have hnatS : ΦS.equiv.functor.map ((@DerivedCategory.Qh ModS _ _ hS₀).map (qS.map
          ((NatIso.mapHomologicalComplex (Sheaf.modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app K))) ≫
        ΦS.eQh.hom.app (((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ)).obj (qR.obj K)) =
      ΦS.eQh.hom.app (((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ)).obj (qR.obj K)) ≫
        (@DerivedCategory.Qh ModS _ _ hS₁).map (qS.map
          ((NatIso.mapHomologicalComplex (Sheaf.modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app K)) :=
      ΦS.eQh.hom.naturality (qS.map ((NatIso.mapHomologicalComplex
        (Sheaf.modulePullbackTwoIso a) (ComplexShape.up ℤ)).hom.app K))
    rw [← Category.assoc (ΦS.eQh.hom.app _), ← hnatS, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
    rw [← ΦS.equiv.functor.map_comp, ← ΦS.equiv.functor.map_comp, ht0]
  have hX := congrArg (fun η => η.app X ≫ lamf'.hom.app X) hNat
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hX
  simpa [Category.assoc] using hX

/-- `derivedPullbackLocIso` intertwines `totalPullbackIdentityComparison`. -/
private theorem derivedPullbackLocIso_id
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    (ΦR : DerivedLocComparison hR₀ hR₁)
    [(Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).Additive]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hR₀))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hR₁))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (X : @DerivedCategory _ _ _ hR₀) :
    letI := hR₀; letI := hR₁
    ΦR.equiv.functor.map ((@Sheaf.totalPullbackIdentityComparison _ _ _ _ _ _ R hR₀ _ _).hom.app X) =
    (derivedPullbackLocIso R R (Sheaf.RingedToposMorphism.id R) ΦR ΦR).hom.app X ≫
      (@Sheaf.totalPullbackIdentityComparison _ _ _ _ _ _ R hR₁ _ _).hom.app (ΦR.equiv.functor.obj X) := by
  letI := hR₀; letI := hR₁
  let ModR := SheafOfModules (ringCatSheaf R)
  let WR := HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)
  let idR := Sheaf.RingedToposMorphism.id R
  let G0 := (Sheaf.modulePullback R R idR).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    (@DerivedCategory.Qh ModR _ _ hR₀)
  let L0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R R idR hR₀ hR₀
  let L1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R R idR hR₁ hR₁
  let ε0 := G0.totalLeftDerivedCounit (@DerivedCategory.Qh ModR _ _ hR₀) WR
  let α0 : (@DerivedCategory.Qh ModR _ _ hR₀) ⋙ (L0 ⋙ ΦR.equiv.functor) ⟶ G0 ⋙ ΦR.equiv.functor :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε0 ΦR.equiv.functor
  letI : (L0 ⋙ ΦR.equiv.functor).IsLeftDerivedFunctor α0 WR := by
    change ((G0.totalLeftDerived (@DerivedCategory.Qh ModR _ _ hR₀) WR) ⋙ ΦR.equiv.functor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε0 ΦR.equiv.functor) WR
    infer_instance
  let i0 := @Sheaf.totalPullbackIdentityComparison _ _ _ _ _ _ R hR₀ _ _
  let i1 := @Sheaf.totalPullbackIdentityComparison _ _ _ _ _ _ R hR₁ _ _
  let lamId := derivedPullbackLocIso R R idR ΦR ΦR
  have hNat :
      (Functor.leftUnitor ΦR.equiv.functor).inv ≫ Functor.whiskerRight i0.inv ΦR.equiv.functor =
        (Functor.rightUnitor ΦR.equiv.functor).inv ≫
          Functor.whiskerLeft ΦR.equiv.functor i1.inv ≫ lamId.inv := by
    apply (L0 ⋙ ΦR.equiv.functor).leftDerived_ext α0 WR
    apply NatTrans.ext
    funext Y
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    let qR := HomotopyCategory.quotient ModR (ComplexShape.up ℤ)
    let τK := (NatIso.mapHomologicalComplex (Sheaf.modulePullbackIdIso R) (ComplexShape.up ℤ)).app K ≪≫
      (Functor.mapHomologicalComplexIdIso ModR (ComplexShape.up ℤ)).app K
    dsimp only [α0, Functor.whiskerLeft_app, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_inv_app,
      Functor.comp_obj]
    simp only [Category.id_comp, Category.assoc]
    have hc := derivedPullbackLocIso_counit R R idR ΦR ΦR (qR.obj K)
    have hc_inv : lamId.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        ΦR.equiv.functor.map (ε0.app (qR.obj K)) =
      L1.map (ΦR.eQh.hom.app (qR.obj K)) ≫
        (((Sheaf.modulePullback R R idR).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModR _ _ hR₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₁) WR).app (qR.obj K) ≫
        ΦR.eQh.inv.app _ := by
      have h := congrArg (fun u => lamId.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        u ≫ ΦR.eQh.inv.app _) hc
      simp only [lamId, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at h
      dsimp only [Functor.comp_obj] at h
      rw [Category.comp_id] at h
      exact h.symm
    rw [hc_inv]
    have hnat1 : ΦR.eQh.hom.app (qR.obj K) ≫
        i1.inv.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) =
      i1.inv.app (ΦR.equiv.functor.obj ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K))) ≫
        L1.map (ΦR.eQh.hom.app (qR.obj K)) :=
      i1.inv.naturality (ΦR.eQh.hom.app (qR.obj K))
    rw [← reassoc_of% hnat1]
    have hi1 := @Sheaf.totalPullbackIdentityComparison_counit _ _ _ _ _ _ R hR₁ _ _ K
    have hi0 := @Sheaf.totalPullbackIdentityComparison_counit _ _ _ _ _ _ R hR₀ _ _ K
    have hi1' : i1.inv.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) ≫
        (((Sheaf.modulePullback R R idR).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModR _ _ hR₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₁) WR).app (qR.obj K) =
      (@DerivedCategory.Qh ModR _ _ hR₁).map (qR.map τK.inv) := by
      apply (cancel_mono ((@DerivedCategory.Qh ModR _ _ hR₁).map (qR.map τK.hom))).1
      rw [Category.assoc, ← Functor.map_comp, ← qR.map_comp, Iso.inv_hom_id, qR.map_id,
        CategoryTheory.Functor.map_id]
      have h := congrArg (fun u => i1.inv.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) ≫ u) hi1
      simp only [i1, qR, ModR, Iso.inv_hom_id_app] at h
      rw [qR.map_comp, Functor.map_comp] at h
      dsimp only [τK, Iso.trans_hom, Iso.app_hom, Functor.id_obj] at h ⊢
      rw [qR.map_comp, Functor.map_comp]
      simpa only [Category.assoc] using h
    have hi0' : i0.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        ε0.app (qR.obj K) = (@DerivedCategory.Qh ModR _ _ hR₀).map (qR.map τK.inv) := by
      apply (cancel_mono ((@DerivedCategory.Qh ModR _ _ hR₀).map (qR.map τK.hom))).1
      rw [Category.assoc, ← Functor.map_comp, ← qR.map_comp, Iso.inv_hom_id, qR.map_id,
        CategoryTheory.Functor.map_id]
      have h := congrArg (fun u => i0.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫ u) hi0
      simp only [i0, qR, ModR, Iso.inv_hom_id_app] at h
      rw [qR.map_comp, Functor.map_comp] at h
      dsimp only [τK, Iso.trans_hom, Iso.app_hom, Functor.id_obj] at h ⊢
      rw [qR.map_comp, Functor.map_comp]
      simpa only [Category.assoc] using h
    rw [reassoc_of% hi1', ← ΦR.equiv.functor.map_comp, hi0']
    have hnatR := ΦR.eQh.hom.naturality (qR.map τK.inv)
    dsimp only [Functor.comp_map, Functor.id_obj] at hnatR
    rw [← Category.assoc, ← hnatR, Category.assoc]
    erw [Iso.hom_inv_id_app, Category.comp_id]
  have hX := congrArg (fun η => ΦR.equiv.functor.map (i0.hom.app X) ≫ η.app X ≫
    lamId.hom.app X ≫ i1.hom.app (ΦR.equiv.functor.obj X)) hNat
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_inv_app, Functor.id_obj] at hX
  simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    Category.comp_id, ← ΦR.equiv.functor.map_comp_assoc, Iso.hom_inv_id_app,
    ΦR.equiv.functor.map_id] at hX
  dsimp only [Functor.id_obj] at hX
  rw [Category.comp_id] at hX
  exact hX.symm

/-- `derivedPullbackLocIso` intertwines `totalPullbackCompositionComparison`. -/
private theorem derivedPullbackLocIso_comp
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (T : Sheaf H CommRingCat.{w})
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    {hT₀ hT₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁)
    (ΦT : DerivedLocComparison hT₀ hT₁)
    [(Sheaf.modulePullback R S f).Additive]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hS₀))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hS₁))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback S T g).Additive]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hT₀))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hT₁))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R T (f.comp g)).Additive]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R T (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hT₀))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [@Functor.HasLeftDerivedFunctor _ _ _ _
      ((Sheaf.modulePullback R T (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh _ _ _ hT₁))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (X : @DerivedCategory _ _ _ hR₀) :
    letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁; letI := hT₀; letI := hT₁
    let Lf0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₀ hS₀
    let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ S T g hS₁ hT₁
    ΦT.equiv.functor.map
        ((@Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S T f g
          hR₀ hS₀ hT₀ _ _ _ _ _ _).hom.app X) ≫
      (derivedPullbackLocIso S T g ΦS ΦT).hom.app (Lf0.obj X) ≫
      Lg1.map ((derivedPullbackLocIso R S f ΦR ΦS).hom.app X) =
    (derivedPullbackLocIso R T (f.comp g) ΦR ΦT).hom.app X ≫
      (@Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S T f g
        hR₁ hS₁ hT₁ _ _ _ _ _ _).hom.app (ΦR.equiv.functor.obj X) := by
  letI := hR₀; letI := hR₁; letI := hS₀; letI := hS₁; letI := hT₀; letI := hT₁
  let ModR := SheafOfModules (ringCatSheaf R)
  let ModS := SheafOfModules (ringCatSheaf S)
  let ModT := SheafOfModules (ringCatSheaf T)
  let WR := HomotopyCategory.quasiIso ModR (ComplexShape.up ℤ)
  let WS := HomotopyCategory.quasiIso ModS (ComplexShape.up ℤ)
  let Gfg0 := (Sheaf.modulePullback R T (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    (@DerivedCategory.Qh ModT _ _ hT₀)
  let Lf0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₀ hS₀
  let Lg0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ S T g hS₀ hT₀
  let Lfg0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R T (f.comp g) hR₀ hT₀
  let Lf1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₁ hS₁
  let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ S T g hS₁ hT₁
  let Lfg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R T (f.comp g) hR₁ hT₁
  let εfg0 := Gfg0.totalLeftDerivedCounit (@DerivedCategory.Qh ModR _ _ hR₀) WR
  let α0 : (@DerivedCategory.Qh ModR _ _ hR₀) ⋙ (Lfg0 ⋙ ΦT.equiv.functor) ⟶ Gfg0 ⋙ ΦT.equiv.functor :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight εfg0 ΦT.equiv.functor
  letI : (Lfg0 ⋙ ΦT.equiv.functor).IsLeftDerivedFunctor α0 WR := by
    change ((Gfg0.totalLeftDerived (@DerivedCategory.Qh ModR _ _ hR₀) WR) ⋙ ΦT.equiv.functor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight εfg0 ΦT.equiv.functor) WR
    infer_instance
  let c0 := @Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S T f g
    hR₀ hS₀ hT₀ _ _ _ _ _ _
  let c1 := @Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S T f g
    hR₁ hS₁ hT₁ _ _ _ _ _ _
  let lamf := derivedPullbackLocIso R S f ΦR ΦS
  let lamg := derivedPullbackLocIso S T g ΦS ΦT
  let lamfg := derivedPullbackLocIso R T (f.comp g) ΦR ΦT
  have hNat :
      Functor.whiskerRight c0.inv ΦT.equiv.functor =
        (Functor.associator Lf0 Lg0 ΦT.equiv.functor).hom ≫
          Functor.whiskerLeft Lf0 lamg.hom ≫
          (Functor.associator Lf0 ΦS.equiv.functor Lg1).inv ≫
          Functor.whiskerRight lamf.hom Lg1 ≫
          (Functor.associator ΦR.equiv.functor Lf1 Lg1).hom ≫
          Functor.whiskerLeft ΦR.equiv.functor c1.inv ≫ lamfg.inv := by
    apply (Lfg0 ⋙ ΦT.equiv.functor).leftDerived_ext α0 WR
    apply NatTrans.ext
    funext Y
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    let qR := HomotopyCategory.quotient ModR (ComplexShape.up ℤ)
    let qS := HomotopyCategory.quotient ModS (ComplexShape.up ℤ)
    let qT := HomotopyCategory.quotient ModT (ComplexShape.up ℤ)
    let τK := (Functor.mapHomologicalComplexCompIso
      (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).app K
    dsimp only [α0, Functor.whiskerLeft_app, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.whiskerRight_app, Functor.comp_obj]
    simp only [Functor.comp_obj, Category.id_comp, Category.comp_id, Category.assoc]
    erw [Category.id_comp, Category.id_comp, Category.id_comp]
    have hcfg := derivedPullbackLocIso_counit R T (f.comp g) ΦR ΦT (qR.obj K)
    have hcfg_inv : lamfg.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        ΦT.equiv.functor.map (εfg0.app (qR.obj K)) =
      Lfg1.map (ΦR.eQh.hom.app (qR.obj K)) ≫
        (((Sheaf.modulePullback R T (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModT _ _ hT₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₁) WR).app (qR.obj K) ≫
        ΦT.eQh.inv.app _ := by
      have h := congrArg (fun u => lamfg.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        u ≫ ΦT.eQh.inv.app _) hcfg
      simp only [lamfg, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at h
      erw [Category.comp_id] at h
      exact h.symm
    rw [hcfg_inv]
    have hnat1 : Lg1.map (Lf1.map (ΦR.eQh.hom.app (qR.obj K))) ≫
        c1.inv.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) =
      c1.inv.app (ΦR.equiv.functor.obj ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K))) ≫
        Lfg1.map (ΦR.eQh.hom.app (qR.obj K)) :=
      c1.inv.naturality (ΦR.eQh.hom.app (qR.obj K))
    rw [← reassoc_of% hnat1]
    have hc1 := @Sheaf.totalPullbackCompositionComparison_counit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S T f g
      hR₁ hS₁ hT₁ _ _ _ _ _ _ K
    have hc0 := @Sheaf.totalPullbackCompositionComparison_counit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S T f g
      hR₀ hS₀ hT₀ _ _ _ _ _ _ K
    have hc1' : c1.inv.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) ≫
        (((Sheaf.modulePullback R T (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModT _ _ hT₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₁) WR).app (qR.obj K) =
      Lg1.map ((((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModS _ _ hS₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₁) WR).app (qR.obj K)) ≫
        (((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModT _ _ hT₁)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModS _ _ hS₁) WS).app
              (qS.obj (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (@DerivedCategory.Qh ModT _ _ hT₁).map (qT.map τK.hom) := by
      apply (cancel_mono ((@DerivedCategory.Qh ModT _ _ hT₁).map (qT.map τK.inv))).1
      simp only [Category.assoc, ← Functor.map_comp, ← qT.map_comp, Iso.hom_inv_id, qT.map_id]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      have h := congrArg (fun u => c1.inv.app ((@DerivedCategory.Qh ModR _ _ hR₁).obj (qR.obj K)) ≫ u) hc1
      dsimp only [c1, qR, ModR] at h
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at h
      exact h.symm
    have hc0' : c0.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫
        εfg0.app (qR.obj K) =
      Lg0.map ((((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModS _ _ hS₀)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModR _ _ hR₀) WR).app (qR.obj K)) ≫
        (((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (@DerivedCategory.Qh ModT _ _ hT₀)).totalLeftDerivedCounit
            (@DerivedCategory.Qh ModS _ _ hS₀) WS).app
              (qS.obj (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (@DerivedCategory.Qh ModT _ _ hT₀).map (qT.map τK.hom) := by
      apply (cancel_mono ((@DerivedCategory.Qh ModT _ _ hT₀).map (qT.map τK.inv))).1
      simp only [Category.assoc, ← Functor.map_comp, ← qT.map_comp, Iso.hom_inv_id, qT.map_id]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      have h := congrArg (fun u => c0.inv.app ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K)) ≫ u) hc0
      dsimp only [c0, qR, ModR] at h
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at h
      exact h.symm
    rw [reassoc_of% hc1', ← Lg1.map_comp_assoc, ← Lg1.map_comp_assoc]
    have hcf := derivedPullbackLocIso_counit R S f ΦR ΦS (qR.obj K)
    rw [Category.assoc (lamf.hom.app _), hcf, Lg1.map_comp, Category.assoc]
    have hnatg :
        ΦT.equiv.functor.map (Lg0.map ((((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            (@DerivedCategory.Qh ModS _ _ hS₀)).totalLeftDerivedCounit
              (@DerivedCategory.Qh ModR _ _ hR₀) WR).app (qR.obj K))) ≫
          lamg.hom.app ((@DerivedCategory.Qh ModS _ _ hS₀).obj
            (((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ)).obj (qR.obj K))) =
        lamg.hom.app (Lf0.obj ((@DerivedCategory.Qh ModR _ _ hR₀).obj (qR.obj K))) ≫
          Lg1.map (ΦS.equiv.functor.map ((((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            (@DerivedCategory.Qh ModS _ _ hS₀)).totalLeftDerivedCounit
              (@DerivedCategory.Qh ModR _ _ hR₀) WR).app (qR.obj K))) :=
      lamg.hom.naturality ((((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (@DerivedCategory.Qh ModS _ _ hS₀)).totalLeftDerivedCounit
          (@DerivedCategory.Qh ModR _ _ hR₀) WR).app (qR.obj K))
    rw [← Category.assoc (lamg.hom.app _), ← hnatg, Category.assoc]
    have hcg := derivedPullbackLocIso_counit S T g ΦS ΦT
      (qS.obj (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    erw [reassoc_of% hcg]
    have hnatT := ΦT.eQh.hom.naturality (qT.map τK.hom)
    dsimp only [Functor.comp_map] at hnatT
    rw [← Category.assoc (ΦT.eQh.hom.app _)]
    erw [← hnatT]
    rw [Category.assoc]
    erw [Iso.hom_inv_id_app, Category.comp_id]
    rw [← ΦT.equiv.functor.map_comp, ← ΦT.equiv.functor.map_comp,
      ← ΦT.equiv.functor.map_comp]
    erw [hc0']
  have hX := congrArg (fun η => ΦT.equiv.functor.map (c0.hom.app X) ≫ η.app X ≫
    lamfg.hom.app X ≫ c1.hom.app (ΦR.equiv.functor.obj X)) hNat
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj] at hX
  simp only [Functor.comp_obj, Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id, ← ΦT.equiv.functor.map_comp_assoc, Iso.hom_inv_id_app,
    ΦT.equiv.functor.map_id] at hX
  erw [Category.id_comp, Category.id_comp, Category.comp_id] at hX
  exact hX.symm

/-- `derivedPullbackLocIso` intertwines `ringedToposDerivedPullbackSquareIso`. -/
private theorem derivedPullbackLocIso_square
    {C D C' D' : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} C'] [SmallCategory.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (f' : Sheaf.RingedToposMorphism R' S')
    (h : Sheaf.RingedToposMorphism R R') (g : Sheaf.RingedToposMorphism S S')
    (e : Sheaf.RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hR'₀ hR'₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    {hS'₀ hS'₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦR' : DerivedLocComparison hR'₀ hR'₁)
    (ΦS : DerivedLocComparison hS₀ hS₁) (ΦS' : DerivedLocComparison hS'₀ hS'₁)
    (X : @DerivedCategory _ _ _ hR₀) :
    letI := hR₀; letI := hR₁; letI := hR'₀; letI := hR'₁
    letI := hS₀; letI := hS₁; letI := hS'₀; letI := hS'₁
    let Lh0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R R' h hR₀ hR'₀
    let Lf0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₀ hS₀
    let Lf'1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R' S' f' hR'₁ hS'₁
    let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ S S' g hS₁ hS'₁
    let θ0 := (letI := hR₀; letI := hR'₀; letI := hS₀; letI := hS'₀; ringedToposDerivedPullbackSquareIso f f' h g e)
    let θ1 := (letI := hR₁; letI := hR'₁; letI := hS₁; letI := hS'₁; ringedToposDerivedPullbackSquareIso f f' h g e)
    ΦS'.equiv.functor.map (θ0.hom.app X) ≫
      (derivedPullbackLocIso S S' g ΦS ΦS').hom.app (Lf0.obj X) ≫
      Lg1.map ((derivedPullbackLocIso R S f ΦR ΦS).hom.app X) =
    (derivedPullbackLocIso R' S' f' ΦR' ΦS').hom.app (Lh0.obj X) ≫
      Lf'1.map ((derivedPullbackLocIso R R' h ΦR ΦR').hom.app X) ≫
      θ1.hom.app (ΦR.equiv.functor.obj X) := by
  letI := hR₀; letI := hR₁; letI := hR'₀; letI := hR'₁
  letI := hS₀; letI := hS₁; letI := hS'₀; letI := hS'₁
  intro Lh0 Lf0 Lf'1 Lg1 θ0 θ1
  have hf0 := (by letI := hR₀; letI := hS₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := S) f)
  have hf1 := (by letI := hR₁; letI := hS₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := S) f)
  have hf'0 := (by letI := hR'₀; letI := hS'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R') (S := S') f')
  have hf'1 := (by letI := hR'₁; letI := hS'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R') (S := S') f')
  have hh0 := (by letI := hR₀; letI := hR'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := R') h)
  have hh1 := (by letI := hR₁; letI := hR'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := R') h)
  have hg0 := (by letI := hS₀; letI := hS'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := S) (S := S') g)
  have hg1 := (by letI := hS₁; letI := hS'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := S) (S := S') g)
  have hfg0 := (by letI := hR₀; letI := hS'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := S') (f.comp g))
  have hfg1 := (by letI := hR₁; letI := hS'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := S') (f.comp g))
  have hhf'0 := (by letI := hR₀; letI := hS'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := S') (h.comp f'))
  have hhf'1 := (by letI := hR₁; letI := hS'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := R) (S := S') (h.comp f'))
  letI := hf0.choose; letI := hf0.choose_spec; letI := hf1.choose_spec
  letI := hf'0.choose; letI := hf'0.choose_spec; letI := hf'1.choose_spec
  letI := hh0.choose; letI := hh0.choose_spec; letI := hh1.choose_spec
  letI := hg0.choose; letI := hg0.choose_spec; letI := hg1.choose_spec
  letI := hfg0.choose; letI := hfg0.choose_spec; letI := hfg1.choose_spec
  letI := hhf'0.choose; letI := hhf'0.choose_spec; letI := hhf'1.choose_spec
  have hComp1 := derivedPullbackLocIso_comp R S S' f g ΦR ΦS ΦS' X
  have hComp2 := derivedPullbackLocIso_comp R R' S' h f' ΦR ΦR' ΦS' X
  have hTwo := derivedPullbackLocIso_twoIso R S' e ΦR ΦS' X
  have hComp2_inv :
      ΦS'.equiv.functor.map ((@Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R R' S' h f'
          hR₀ hR'₀ hS'₀ _ _ _ _ _ _).inv.app X) ≫
        (derivedPullbackLocIso R S' (h.comp f') ΦR ΦS').hom.app X =
      (derivedPullbackLocIso R' S' f' ΦR' ΦS').hom.app (Lh0.obj X) ≫
        Lf'1.map ((derivedPullbackLocIso R R' h ΦR ΦR').hom.app X) ≫
        (@Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R R' S' h f'
          hR₁ hR'₁ hS'₁ _ _ _ _ _ _).inv.app (ΦR.equiv.functor.obj X) := by
    have h := congrArg (fun u => ΦS'.equiv.functor.map
      ((@Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R R' S' h f'
        hR₀ hR'₀ hS'₀ _ _ _ _ _ _).inv.app X) ≫ u ≫
      (@Sheaf.totalPullbackCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R R' S' h f'
        hR₁ hR'₁ hS'₁ _ _ _ _ _ _).inv.app (ΦR.equiv.functor.obj X)) hComp2
    simp only [Category.assoc, Iso.hom_inv_id_app,
      ← ΦS'.equiv.functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp] at h
    erw [Category.comp_id] at h
    exact h.symm
  have hTwo_inv :
      ΦS'.equiv.functor.map ((@Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S'
          (f.comp g) (h.comp f') hR₀ hS'₀ _ _ _ _ e).inv.app X) ≫
        (derivedPullbackLocIso R S' (f.comp g) ΦR ΦS').hom.app X =
      (derivedPullbackLocIso R S' (h.comp f') ΦR ΦS').hom.app X ≫
        (@Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S'
          (f.comp g) (h.comp f') hR₁ hS'₁ _ _ _ _ e).inv.app (ΦR.equiv.functor.obj X) := by
    have h := congrArg (fun u => ΦS'.equiv.functor.map
      ((@Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S'
        (f.comp g) (h.comp f') hR₀ hS'₀ _ _ _ _ e).inv.app X) ≫ u ≫
      (@Sheaf.totalPullbackTwoMorphismComparison _ _ _ _ _ _ _ _ _ _ _ _ R S'
        (f.comp g) (h.comp f') hR₁ hS'₁ _ _ _ _ e).inv.app (ΦR.equiv.functor.obj X)) hTwo
    simp only [Category.assoc, Iso.hom_inv_id_app,
      ← ΦS'.equiv.functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp] at h
    erw [Category.comp_id] at h
    exact h.symm
  dsimp only [θ0, θ1, ringedToposDerivedPullbackSquareIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app]
  simp only [ΦS'.equiv.functor.map_comp, Category.assoc]
  rw [hComp1, reassoc_of% hTwo_inv, reassoc_of% hComp2_inv]

/-- `derivedPullbackLocIso` intertwines `ringedToposCotangentMap`. -/
private theorem derivedPullbackLocIso_cotangentMap
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {hB₀ hB₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))}
    {hB'₀ hB'₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))}
    (ΦB : DerivedLocComparison hB₀ hB₁) (ΦB' : DerivedLocComparison hB'₀ hB'₁) :
    let K0 := cotangentCochainComplexOfSheafMap φ
    let K1 := cotangentCochainComplexOfSheafMap φ'
    let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ B B' g hB₁ hB'₁
    ΦB'.equiv.functor.map (letI := hB₀; letI := hB'₀; ringedToposCotangentMap φ φ' g a comm) ≫
      ΦB'.eQ.hom.app K1 =
    (derivedPullbackLocIso B B' g ΦB ΦB').hom.app ((@DerivedCategory.Q _ _ _ hB₀).obj K0) ≫
      Lg1.map (ΦB.eQ.hom.app K0) ≫
      (letI := hB₁; letI := hB'₁; ringedToposCotangentMap φ φ' g a comm) := by
  intro K0 K1 Lg1
  letI : (Sheaf.modulePullback B B' g).Additive :=
    (@Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ B B' g hB₀ hB'₀).choose
  have hdef0 := by letI := hB₀; letI := hB'₀; exact ringedToposCotangentMap_def φ φ' g a comm
  have hdef1 := by letI := hB₁; letI := hB'₁; exact ringedToposCotangentMap_def φ φ' g a comm
  rw [hdef0, hdef1]
  dsimp only
  simp only [ΦB'.equiv.functor.map_comp, Category.assoc]
  have hnatQ := ΦB'.eQ.hom.naturality
    ((HomologicalComplex.mapExtendCanonicalIso (Sheaf.modulePullback B B' g)
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap φ))
      ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map
      (((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
        (Sheaf.modulePullback B B' g)).app (cotangentSimplicialModuleOfSheafMap φ)).hom ≫
      (AlgebraicTopology.alternatingFaceMapComplex _).map
        ((((Sheaf.modulePullbackDirectImageAdjunction B B' g).whiskerRight _).homEquiv _ _).symm
          (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose)))
  dsimp only [Functor.comp_map] at hnatQ
  change ΦB'.equiv.functor.map ((@DerivedCategory.Q _ _ _ hB'₀).map _) ≫ ΦB'.eQ.hom.app K1 =
    ΦB'.eQ.hom.app (((Sheaf.modulePullback B B' g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (cotangentCochainComplexOfSheafMap φ)) ≫ _ at hnatQ
  rw [hnatQ]
  have hQ0 : ΦB.eQ.hom.app K0 ≫ (@DerivedCategory.quotientCompQhIso _ _ _ hB₁).inv.app K0 =
      ΦB.equiv.functor.map ((@DerivedCategory.quotientCompQhIso _ _ _ hB₀).inv.app K0) ≫
        ΦB.eQh.hom.app ((HomotopyCategory.quotient _ _).obj K0) := by
    simp [DerivedLocComparison.eQ, Category.assoc]
  have hQ1 (C : CochainComplex (SheafOfModules (ringCatSheaf B')) ℤ) :
      ΦB'.equiv.functor.map ((@DerivedCategory.quotientCompQhIso _ _ _ hB'₀).hom.app C) ≫
      ΦB'.eQ.hom.app C =
      ΦB'.eQh.hom.app ((HomotopyCategory.quotient _ _).obj C) ≫
        (@DerivedCategory.quotientCompQhIso _ _ _ hB'₁).hom.app C := by
    simp [DerivedLocComparison.eQ, Category.assoc]
  rw [← Lg1.map_comp_assoc, hQ0, Lg1.map_comp, Category.assoc]
  have hnatLam := (derivedPullbackLocIso B B' g ΦB ΦB').hom.naturality
    ((@DerivedCategory.quotientCompQhIso _ _ _ hB₀).inv.app K0)
  dsimp only [Functor.comp_map] at hnatLam
  rw [← reassoc_of% hnatLam]
  congr 1
  have hc := derivedPullbackLocIso_counit B B' g ΦB ΦB' ((HomotopyCategory.quotient _ _).obj K0)
  rw [reassoc_of% (hQ1 _)]
  dsimp only [K0]
  erw [reassoc_of% hc]
  rfl

/-- `derivedPullbackLocIso` intertwines `ringedToposCotangentBaseChange`. -/
private theorem derivedPullbackLocIso_cotangentBaseChange
    {C D C' D' : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} C'] [SmallCategory.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (f' : Sheaf.RingedToposMorphism R' S')
    (h : Sheaf.RingedToposMorphism R R') (g : Sheaf.RingedToposMorphism S S')
    (e : Sheaf.RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    {hS'₀ hS'₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))}
    (ΦS : DerivedLocComparison hS₀ hS₁) (ΦS' : DerivedLocComparison hS'₀ hS'₁) :
    let K0 := cotangentCochainComplexOfSheafMap f.structureMap
    let K1 := cotangentCochainComplexOfSheafMap f'.structureMap
    let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ S S' g hS₁ hS'₁
    ΦS'.equiv.functor.map (letI := hS₀; letI := hS'₀; ringedToposCotangentBaseChange f f' h g e) ≫
      ΦS'.eQ.hom.app K1 =
    (derivedPullbackLocIso S S' g ΦS ΦS').hom.app ((@DerivedCategory.Q _ _ _ hS₀).obj K0) ≫
      Lg1.map (ΦS.eQ.hom.app K0) ≫
      (letI := hS₁; letI := hS'₁; ringedToposCotangentBaseChange f f' h g e) := by
  have h0 := by letI := hS₀; letI := hS'₀; exact ringedToposCotangentBaseChange_def f f' h g e
  have h1 := by letI := hS₁; letI := hS'₁; exact ringedToposCotangentBaseChange_def f f' h g e
  rw [h0, h1]
  exact derivedPullbackLocIso_cotangentMap f.structureMap f'.structureMap g
    (Sheaf.RingedToposMorphism.squareBaseRingMap f f' h g e).1
    (Sheaf.RingedToposMorphism.squareBaseRingMap f f' h g e).2 ΦS ΦS'

/-- `derivedPullbackLocIso` intertwines `ringedToposSinglePullbackComparison`. -/
private theorem derivedPullbackLocIso_singlePullback
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (g : Sheaf.RingedToposMorphism R S) (n : ℤ)
    (M : SheafOfModules (ringCatSheaf R))
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁) :
    let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S g hR₁ hS₁
    ΦS.equiv.functor.map (letI := hR₀; letI := hS₀; ringedToposSinglePullbackComparison g n M) ≫
      (ΦS.singleIso n ((Sheaf.modulePullback R S g).obj M)).hom =
    (derivedPullbackLocIso R S g ΦR ΦS).hom.app ((@DerivedCategory.singleFunctor _ _ _ hR₀ n).obj M) ≫
      Lg1.map (ΦR.singleIso n M).hom ≫
      (letI := hR₁; letI := hS₁; ringedToposSinglePullbackComparison g n M) := by
  let F := Sheaf.modulePullback R S g
  let H0 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S g hR₀ hS₀
  letI : F.Additive := H0.choose
  let sM := (CochainComplex.singleFunctor _ n).obj M
  let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S g hR₁ hS₁
  dsimp only
  dsimp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison,
    Sheaf.ringedToposPullbackCochainComparison, DerivedLocComparison.singleIso,
    Iso.app_hom, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj]
  simp only [Category.id_comp, ΦS.equiv.functor.map_comp, Category.assoc]
  have hS0 : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hR₀ n).hom.app M) = 𝟙 _ := rfl
  have hS1 : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hR₁ n).hom.app M) = 𝟙 _ := rfl
  have hT0 : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hS₀ n).inv.app
      ((Sheaf.modulePullback R S g).obj M)) = 𝟙 _ := rfl
  have hT1 : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hS₁ n).inv.app
      ((Sheaf.modulePullback R S g).obj M)) = 𝟙 _ := rfl
  rw [hS0, hS1, hT0, hT1]
  simp only [Functor.comp_obj, ΦS.equiv.functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  have hnatQ : ΦS.equiv.functor.map ((@DerivedCategory.Q _ _ _ hS₀).map
        ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S g)
          (ComplexShape.up ℤ) n).hom.app M)) ≫
      ΦS.eQ.hom.app ((CochainComplex.singleFunctor _ n).obj ((Sheaf.modulePullback R S g).obj M)) =
    ΦS.eQ.hom.app (((Sheaf.modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj sM) ≫
      (@DerivedCategory.Q _ _ _ hS₁).map
        ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S g)
          (ComplexShape.up ℤ) n).hom.app M) :=
    ΦS.eQ.hom.naturality ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M)
  rw [hnatQ]
  have hQ0 : ΦR.eQ.hom.app sM ≫ (@DerivedCategory.quotientCompQhIso _ _ _ hR₁).inv.app sM =
      ΦR.equiv.functor.map ((@DerivedCategory.quotientCompQhIso _ _ _ hR₀).inv.app sM) ≫
        ΦR.eQh.hom.app ((HomotopyCategory.quotient _ _).obj sM) := by
    simp [DerivedLocComparison.eQ, Category.assoc]
  have hQ1 (C : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ) :
      ΦS.equiv.functor.map ((@DerivedCategory.quotientCompQhIso _ _ _ hS₀).hom.app C) ≫
      ΦS.eQ.hom.app C =
      ΦS.eQh.hom.app ((HomotopyCategory.quotient _ _).obj C) ≫
        (@DerivedCategory.quotientCompQhIso _ _ _ hS₁).hom.app C := by
    simp [DerivedLocComparison.eQ, Category.assoc]
  rw [← Lg1.map_comp_assoc, hQ0, Lg1.map_comp, Category.assoc]
  have hnatLam := (derivedPullbackLocIso R S g ΦR ΦS).hom.naturality
    ((@DerivedCategory.quotientCompQhIso _ _ _ hR₀).inv.app sM)
  dsimp only [Functor.comp_map, sM] at hnatLam
  erw [← reassoc_of% hnatLam]
  congr 1
  rw [reassoc_of% (hQ1 _)]
  have hnatS := ΦS.eQh.hom.naturality ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app sM)
  dsimp only [Functor.comp_map] at hnatS
  erw [reassoc_of% hnatS]
  have hc := derivedPullbackLocIso_counit R S g ΦR ΦS ((HomotopyCategory.quotient _ _).obj sM)
  dsimp only [sM]
  erw [reassoc_of% hc]

/-- `derivedPullbackLocIso` intertwines `derivedPullbackTopHomologyIso`. -/
private theorem derivedPullbackLocIso_topHomology
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S)
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦS : DerivedLocComparison hS₀ hS₁)
    (L : @DerivedCategory _ _ _ hR₀) (n : ℤ) (hL : @DerivedCategory.IsLE _ _ _ hR₀ L n) :
    let hL1 : @DerivedCategory.IsLE _ _ _ hR₁ (ΦR.equiv.functor.obj L) n :=
      (ΦR.homologyIso_props n).2.1 L |>.1 hL
    let Lf0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₀ hS₀
    (ΦS.homologyIso n).hom.app (Lf0.obj L) ≫
      (letI := hR₀; letI := hS₀; derivedPullbackTopHomologyIso f L n hL).hom =
    (@DerivedCategory.homologyFunctor _ _ _ hS₁ n).map
        ((derivedPullbackLocIso R S f ΦR ΦS).hom.app L) ≫
      (letI := hR₁; letI := hS₁; derivedPullbackTopHomologyIso f
        (ΦR.equiv.functor.obj L) n hL1).hom ≫
      (Sheaf.modulePullback R S f).map ((ΦR.homologyIso n).hom.app L) := by
  intro hL1 Lf0
  let Lf1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₁ hS₁
  let V0 := (@DerivedCategory.homologyFunctor _ _ _ hR₀ n).obj L
  let V1 := (@DerivedCategory.homologyFunctor _ _ _ hR₁ n).obj (ΦR.equiv.functor.obj L)
  let eV : V1 ⟶ V0 := (ΦR.homologyIso n).hom.app L
  let q0 := (letI := hR₀; (homologyToSingleAddEquiv L n hL V0).symm (𝟙 V0))
  let q1 := (letI := hR₁; (homologyToSingleAddEquiv (ΦR.equiv.functor.obj L) n hL1 V1).symm (𝟙 V1))
  have hq : q1 ≫ (@DerivedCategory.singleFunctor _ _ _ hR₁ n).map eV =
      ΦR.equiv.functor.map q0 ≫ (ΦR.singleIso n V0).hom := by
    apply (letI := hR₁; (homologyToSingleAddEquiv (ΦR.equiv.functor.obj L) n hL1 V0).injective)
    rw [ΦR.homologyToSingleAddEquiv_comm n L hL V0 q0]
    have hq0_app : (letI := hR₀; homologyToSingleAddEquiv L n hL V0 q0) = 𝟙 V0 := by
      letI := hR₀; exact AddEquiv.apply_symm_apply _ _
    have hq1_app : (letI := hR₁; homologyToSingleAddEquiv (ΦR.equiv.functor.obj L) n hL1 V1 q1) = 𝟙 V1 := by
      letI := hR₁; exact AddEquiv.apply_symm_apply _ _
    rw [hq0_app, Category.comp_id]
    have hnat : (letI := hR₁; homologyToSingleAddEquiv (ΦR.equiv.functor.obj L) n hL1 V0
        (q1 ≫ (@DerivedCategory.singleFunctor _ _ _ hR₁ n).map eV)) =
      (letI := hR₁; homologyToSingleAddEquiv (ΦR.equiv.functor.obj L) n hL1 V1 q1) ≫ eV := by
      letI := hR₁
      change (DerivedCategory.homologyFunctor _ n).map (q1 ≫ (DerivedCategory.singleFunctor _ n).map eV) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V0 =
        ((DerivedCategory.homologyFunctor _ n).map q1 ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V1) ≫ eV
      rw [Functor.map_comp, Category.assoc]
      exact congrArg _ ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.naturality eV)
    rw [hnat, hq1_app, Category.id_comp]
  have hF0 : @DerivedCategory.IsLE _ _ _ hS₀ (Lf0.obj L) n :=
    (letI := hR₀; letI := hS₀; derivedPullbackTopHomology_isIso f L n hL).choose
  have hF1 : @DerivedCategory.IsLE _ _ _ hS₁ (Lf1.obj (ΦR.equiv.functor.obj L)) n :=
    (letI := hR₁; letI := hS₁; derivedPullbackTopHomology_isIso f (ΦR.equiv.functor.obj L) n hL1).choose
  have hF01 : @DerivedCategory.IsLE _ _ _ hS₁ (ΦS.equiv.functor.obj (Lf0.obj L)) n :=
    (ΦS.homologyIso_props n).2.1 (Lf0.obj L) |>.1 hF0
  have hdef0 := by
    letI := hR₀; letI := hS₀
    exact (derivedPullbackTopHomologyIso_def f L n hL).trans
      (derivedPullbackTopHomologyMap_def f L n hL hF0)
  have hdef1 := by
    letI := hR₁; letI := hS₁
    exact (derivedPullbackTopHomologyIso_def f (ΦR.equiv.functor.obj L) n hL1).trans
      (derivedPullbackTopHomologyMap_def f (ΦR.equiv.functor.obj L) n hL1 hF1)
  rw [hdef0, hdef1]
  dsimp only
  rw [← ΦS.homologyToSingleAddEquiv_comm n (Lf0.obj L) hF0 ((Sheaf.modulePullback R S f).obj V0)]
  rw [ΦS.equiv.functor.map_comp, Category.assoc,
    derivedPullbackLocIso_singlePullback f n V0 ΦR ΦS]
  have hnatLam := (derivedPullbackLocIso R S f ΦR ΦS).hom.naturality q0
  dsimp only [Functor.comp_map] at hnatLam
  rw [← Category.assoc (ΦS.equiv.functor.map _), hnatLam, Category.assoc,
    ← Lf1.map_comp_assoc, ← hq, Lf1.map_comp, Category.assoc]
  have hnatS : Lf1.map ((@DerivedCategory.singleFunctor _ _ _ hR₁ n).map eV) ≫
      (@ringedToposSinglePullbackComparison _ _ _ _ _ _ _ _ _ _ _ _ R S hR₁ hS₁ f n V0) =
    (@ringedToposSinglePullbackComparison _ _ _ _ _ _ _ _ _ _ _ _ R S hR₁ hS₁ f n V1) ≫
      (@DerivedCategory.singleFunctor _ _ _ hS₁ n).map ((Sheaf.modulePullback R S f).map eV) := by
    let F := Sheaf.modulePullback R S f
    let H1 := @Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ _ _ _ _ _ _ _ _ _ _ R S f hR₁ hS₁
    letI : F.Additive := H1.choose
    dsimp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison]
    have hS1' : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hR₁ n).hom.app V0) = 𝟙 _ := rfl
    have hS1'' : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hR₁ n).hom.app V1) = 𝟙 _ := rfl
    have hT1' : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hS₁ n).inv.app (F.obj V0)) = 𝟙 _ := rfl
    have hT1'' : ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hS₁ n).inv.app (F.obj V1)) = 𝟙 _ := rfl
    rw [hS1', hS1'', hT1', hT1'']
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    erw [Category.comp_id, Category.comp_id]
    have h1 := (letI := hR₁; letI := hS₁; Sheaf.ringedToposPullbackCochainComparison R S f).naturality
      ((CochainComplex.singleFunctor _ n).map eV)
    dsimp only [Functor.comp_map] at h1
    change Lf1.map ((@DerivedCategory.singleFunctor _ _ _ hR₁ n).map eV) ≫ _ = _ at h1
    rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp]
    change _ ≫ (@DerivedCategory.Q _ _ _ hS₁).map _ =
      (_ ≫ (@DerivedCategory.Q _ _ _ hS₁).map _) ≫
        (@DerivedCategory.Q _ _ _ hS₁).map ((CochainComplex.singleFunctor _ n).map (F.map eV))
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    exact (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.naturality eV
  rw [hnatS]
  change (@DerivedCategory.homologyFunctor _ _ _ hS₁ n).map
      ((derivedPullbackLocIso R S f ΦR ΦS).hom.app L ≫
        Lf1.map q1 ≫
        (@ringedToposSinglePullbackComparison _ _ _ _ _ _ _ _ _ _ _ _ R S hR₁ hS₁ f n V1) ≫
        (@DerivedCategory.singleFunctor _ _ _ hS₁ n).map ((Sheaf.modulePullback R S f).map eV)) ≫
      (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ hS₁ n).hom.app _ =
    (@DerivedCategory.homologyFunctor _ _ _ hS₁ n).map ((derivedPullbackLocIso R S f ΦR ΦS).hom.app L) ≫
      ((@DerivedCategory.homologyFunctor _ _ _ hS₁ n).map
        (Lf1.map q1 ≫ (@ringedToposSinglePullbackComparison _ _ _ _ _ _ _ _ _ _ _ _ R S hR₁ hS₁ f n V1)) ≫
        (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ hS₁ n).hom.app _) ≫
      (Sheaf.modulePullback R S f).map eV
  simp only [Functor.map_comp, Category.assoc]
  have hnatIso := (@DerivedCategory.singleFunctorCompHomologyFunctorIso _ _ _ hS₁ n).hom.naturality
    ((Sheaf.modulePullback R S f).map eV)
  dsimp only [Functor.comp_map, Functor.id_map] at hnatIso
  rw [hnatIso]

/-- For Deligne-Mumford stacks W and V, `derivedPullbackLocIso` and the degree-0 and
degree -1 homology comparisons intertwine `dmEtaleTestDiagonalHomologyIso`. -/
private theorem dmEtaleTestDiagonalHomologyIso_loc_comm
    {W V : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T : Scheme.{0}} (g : (schemeStack T).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    {hW₀ hW₁ : HasDerivedCategory.{1} (Modules W)}
    {hT₀ hT₁ : HasDerivedCategory.{1} (Modules (schemeStack T))}
    (ΦW : DerivedLocComparison hW₀ hW₁) (ΦT : DerivedLocComparison hT₀ hT₁) :
    let F := inducedEtaleRingedToposMorphism (X := W) (X' := schemeStack T) g hW (SDM T)
    let f := inducedEtaleRingedToposMorphism q hV hW
    let d := inducedEtaleRingedToposMorphism (X := twoFibreProductStack q q) (X' := W)
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hD hW
    let Cq := cotangentCochainComplexOfSheafMap.{1} f.structureMap
    let Cδ := cotangentCochainComplexOfSheafMap.{1} d.structureMap
    let L0 := (@DerivedCategory.Q _ _ _ hW₀).obj Cq
    let D0 := (@DerivedCategory.Q _ _ _ hW₀).obj Cδ
    let G0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hW₀ hT₀
    let G1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hW₁ hT₁
    let lamg := derivedPullbackLocIso _ _ F ΦW ΦT
    (ΦT.homologyIso 0).hom.app (G0.obj L0) ≫
      (@dmEtaleTestDiagonalHomologyIso W V hW hV q hq hD T g hW₀ hT₀).hom =
    (@DerivedCategory.homologyFunctor _ _ _ hT₁ 0).map (lamg.hom.app L0 ≫ G1.map (ΦW.eQ.hom.app Cq)) ≫
      (@dmEtaleTestDiagonalHomologyIso W V hW hV q hq hD T g hW₁ hT₁).hom ≫
      (@DerivedCategory.homologyFunctor _ _ _ hT₁ (-1)).map (G1.map (ΦW.eQ.inv.app Cδ) ≫ lamg.inv.app D0) ≫
      (ΦT.homologyIso (-1)).hom.app (G0.obj D0) := by
  intro F f d Cq Cδ L0 D0 G0 G1 lamg
  rw [@dmEtaleTestDiagonalHomologyIso_def W V hW hV q hq hD T g hW₀ hT₀,
    @dmEtaleTestDiagonalHomologyIso_def W V hW hV q hq hD T g hW₁ hT₁]
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hTop0 := derivedPullbackLocIso_topHomology F ΦW ΦT L0 0 (letI := hW₀; ringedToposCotangentComplex_isLE f)
  have hTop1 := derivedPullbackLocIso_topHomology F ΦW ΦT D0 (-1) (letI := hW₀; dmEtaleDiagonalCotangent_isLE hW q hq hD)
  -- Naturality of `derivedPullbackTopHomologyIso` along `ΦW.eQ.hom.app Cq` and `ΦW.eQ.hom.app Cδ`.
  have hNatTop (n : ℤ) (C : CochainComplex (Modules W) ℤ)
      (h0 : @DerivedCategory.IsLE _ _ _ hW₀ ((@DerivedCategory.Q _ _ _ hW₀).obj C) n)
      (h1 : @DerivedCategory.IsLE _ _ _ hW₁ ((@DerivedCategory.Q _ _ _ hW₁).obj C) n) :
      (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F
          (ΦW.equiv.functor.obj ((@DerivedCategory.Q _ _ _ hW₀).obj C)) n
          ((ΦW.homologyIso_props n).2.1 _ |>.1 h0)).hom ≫
        (Sheaf.modulePullback _ _ F).map ((ΦW.homologyIso n).hom.app ((@DerivedCategory.Q _ _ _ hW₀).obj C)) ≫
        (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₀ n).hom.app C) =
      (@DerivedCategory.homologyFunctor _ _ _ hT₁ n).map (G1.map (ΦW.eQ.hom.app C)) ≫
        (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F
          ((@DerivedCategory.Q _ _ _ hW₁).obj C) n h1).hom ≫
        (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₁ n).hom.app C) := by
    have hnat : (@DerivedCategory.homologyFunctor _ _ _ hT₁ n).map (G1.map (ΦW.eQ.hom.app C)) ≫
        (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F
          ((@DerivedCategory.Q _ _ _ hW₁).obj C) n h1).hom =
      (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F
          (ΦW.equiv.functor.obj ((@DerivedCategory.Q _ _ _ hW₀).obj C)) n
          ((ΦW.homologyIso_props n).2.1 _ |>.1 h0)).hom ≫
        (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctor _ _ _ hW₁ n).map (ΦW.eQ.hom.app C)) := by
      letI := hW₁; letI := hT₁
      let h1' : DerivedCategory.IsLE (ΦW.equiv.functor.obj ((@DerivedCategory.Q _ _ _ hW₀).obj C)) n :=
        (ΦW.homologyIso_props n).2.1 _ |>.1 h0
      let hG1 := (derivedPullbackTopHomology_isIso F ((DerivedCategory.Q).obj C) n h1).choose
      let hG1' := (derivedPullbackTopHomology_isIso F
        (ΦW.equiv.functor.obj ((@DerivedCategory.Q _ _ _ hW₀).obj C)) n h1').choose
      rw [derivedPullbackTopHomologyIso_def F _ n h1,
        derivedPullbackTopHomologyIso_def F _ n h1',
        derivedPullbackTopHomologyMap_def F _ n h1 hG1,
        derivedPullbackTopHomologyMap_def F _ n h1' hG1']
      dsimp only
      let α := ΦW.eQ.hom.app C
      let V1 := (DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj C)
      let V1' := (DerivedCategory.homologyFunctor _ n).obj
        (ΦW.equiv.functor.obj ((@DerivedCategory.Q _ _ _ hW₀).obj C))
      let q1 := (homologyToSingleAddEquiv _ n h1 V1).symm (𝟙 V1)
      let q1' := (homologyToSingleAddEquiv _ n h1' V1').symm (𝟙 V1')
      have hq : α ≫ q1 = q1' ≫ (DerivedCategory.singleFunctor _ n).map
          ((DerivedCategory.homologyFunctor _ n).map α) := by
        apply (homologyToSingleAddEquiv _ n h1' V1).injective
        have hL : (homologyToSingleAddEquiv _ n h1' V1) (α ≫ q1) =
            (DerivedCategory.homologyFunctor _ n).map α ≫
              (homologyToSingleAddEquiv _ n h1 V1 q1) := by
          change (DerivedCategory.homologyFunctor _ n).map (α ≫ q1) ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V1 =
            (DerivedCategory.homologyFunctor _ n).map α ≫
              ((DerivedCategory.homologyFunctor _ n).map q1 ≫
                (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V1)
          rw [Functor.map_comp, Category.assoc]
        have hR : (homologyToSingleAddEquiv _ n h1' V1)
            (q1' ≫ (DerivedCategory.singleFunctor _ n).map
              ((DerivedCategory.homologyFunctor _ n).map α)) =
            (homologyToSingleAddEquiv _ n h1' V1' q1') ≫
              (DerivedCategory.homologyFunctor _ n).map α := by
          change (DerivedCategory.homologyFunctor _ n).map
              (q1' ≫ (DerivedCategory.singleFunctor _ n).map ((DerivedCategory.homologyFunctor _ n).map α)) ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V1 =
            ((DerivedCategory.homologyFunctor _ n).map q1' ≫
              (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V1') ≫
              (DerivedCategory.homologyFunctor _ n).map α
          rw [Functor.map_comp, Category.assoc]
          exact congrArg _ ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.naturality _)
        rw [hL, hR, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Category.comp_id, Category.id_comp]
      have hnatS : G1.map ((DerivedCategory.singleFunctor _ n).map
            ((DerivedCategory.homologyFunctor _ n).map α)) ≫
          ringedToposSinglePullbackComparison F n V1 =
        ringedToposSinglePullbackComparison F n V1' ≫
          (DerivedCategory.singleFunctor _ n).map
            ((Sheaf.modulePullback _ _ F).map ((DerivedCategory.homologyFunctor _ n).map α)) := by
        let FF := Sheaf.modulePullback.{1} _ _ F
        let H1 := Sheaf.modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ F
        letI : FF.Additive := H1.choose
        dsimp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison]
        have hS1' : ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app V1) = 𝟙 _ := rfl
        have hS1'' : ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app V1') = 𝟙 _ := rfl
        have hT1' : ((DerivedCategory.singleFunctorIsoCompQ _ n).inv.app (FF.obj V1)) = 𝟙 _ := rfl
        have hT1'' : ((DerivedCategory.singleFunctorIsoCompQ _ n).inv.app (FF.obj V1')) = 𝟙 _ := rfl
        rw [hS1', hS1'', hT1', hT1'']
        simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        erw [Category.comp_id, Category.comp_id]
        have h1nat := (Sheaf.ringedToposPullbackCochainComparison _ _ F).naturality
          ((CochainComplex.singleFunctor _ n).map ((DerivedCategory.homologyFunctor _ n).map α))
        dsimp only [Functor.comp_map] at h1nat
        change G1.map ((DerivedCategory.singleFunctor _ n).map ((DerivedCategory.homologyFunctor _ n).map α)) ≫ _ = _ at h1nat
        rw [← Category.assoc, h1nat, Category.assoc, ← Functor.map_comp]
        change _ ≫ (DerivedCategory.Q).map _ =
          (_ ≫ (DerivedCategory.Q).map _) ≫
            (DerivedCategory.Q).map ((CochainComplex.singleFunctor _ n).map (FF.map _))
        rw [Category.assoc, ← Functor.map_comp]
        congr 2
        exact (HomologicalComplex.singleMapHomologicalComplex FF (ComplexShape.up ℤ) n).hom.naturality _
      change (DerivedCategory.homologyFunctor _ n).map (G1.map α) ≫
          ((DerivedCategory.homologyFunctor _ n).map (G1.map q1 ≫ ringedToposSinglePullbackComparison F n V1) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app _) =
        ((DerivedCategory.homologyFunctor _ n).map (G1.map q1' ≫ ringedToposSinglePullbackComparison F n V1') ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app _) ≫
          (Sheaf.modulePullback _ _ F).map ((DerivedCategory.homologyFunctor _ n).map α)
      rw [← Functor.map_comp_assoc, ← G1.map_comp_assoc, hq, G1.map_comp, Category.assoc, hnatS]
      simp only [Functor.map_comp, Category.assoc]
      congr 2
      exact (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.naturality _
    rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    have hQ := (ΦW.homologyIso_props n).1 C
    have hQ' := congrArg (fun u => (@DerivedCategory.homologyFunctor _ _ _ hW₁ n).map (ΦW.eQ.hom.app C) ≫ u) hQ
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp] at hQ'
    exact hQ'
  have hL_eq : (ΦT.homologyIso 0).hom.app (G0.obj L0) ≫
      (letI := hW₀; letI := hT₀; derivedPullbackTopHomologyIso F L0 0
        (ringedToposCotangentComplex_isLE f)).hom ≫
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₀ 0).hom.app Cq) =
    (@DerivedCategory.homologyFunctor _ _ _ hT₁ 0).map (lamg.hom.app L0 ≫ G1.map (ΦW.eQ.hom.app Cq)) ≫
      (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F _ 0
        (ringedToposCotangentComplex_isLE f)).hom ≫
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₁ 0).hom.app Cq) := by
    rw [reassoc_of% hTop0, hNatTop 0 Cq (letI := hW₀; ringedToposCotangentComplex_isLE f)
      (letI := hW₁; ringedToposCotangentComplex_isLE f), Functor.map_comp, Category.assoc]
    rfl
  have hD_eq : (ΦT.homologyIso (-1)).hom.app (G0.obj D0) ≫
      (letI := hW₀; letI := hT₀; derivedPullbackTopHomologyIso F D0 (-1)
        (dmEtaleDiagonalCotangent_isLE hW q hq hD)).hom ≫
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₀ (-1)).hom.app Cδ) =
    (@DerivedCategory.homologyFunctor _ _ _ hT₁ (-1)).map (lamg.hom.app D0 ≫ G1.map (ΦW.eQ.hom.app Cδ)) ≫
      (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F _ (-1)
        (dmEtaleDiagonalCotangent_isLE hW q hq hD)).hom ≫
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₁ (-1)).hom.app Cδ) := by
    rw [reassoc_of% hTop1, hNatTop (-1) Cδ (letI := hW₀; dmEtaleDiagonalCotangent_isLE hW q hq hD)
      (letI := hW₁; dmEtaleDiagonalCotangent_isLE hW q hq hD), Functor.map_comp, Category.assoc]
    rfl
  rw [@dmEtaleDiagonalHomologyIso_def W V hW hV q hq hD hW₀,
    @dmEtaleDiagonalHomologyIso_def W V hW hV q hq hD hW₁]
  dsimp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, dmEtaleCotangentComplex,
    ringedToposCotangentComplex, dmStackDerivedPullback]
  simp only [Functor.map_comp, Category.assoc]
  change (ΦT.homologyIso 0).hom.app (G0.obj L0) ≫
      (letI := hW₀; letI := hT₀; derivedPullbackTopHomologyIso F L0 0
        (ringedToposCotangentComplex_isLE f)).hom ≫
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₀ 0).hom.app Cq) ≫ _ = _
  have hR_eq :
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₀ (-1)).inv.app Cδ) ≫
        (letI := hW₀; letI := hT₀; derivedPullbackTopHomologyIso F D0 (-1)
          (dmEtaleDiagonalCotangent_isLE hW q hq hD)).inv =
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₁ (-1)).inv.app Cδ) ≫
        (letI := hW₁; letI := hT₁; derivedPullbackTopHomologyIso F _ (-1)
          (dmEtaleDiagonalCotangent_isLE hW q hq hD)).inv ≫
        (@DerivedCategory.homologyFunctor _ _ _ hT₁ (-1)).map (G1.map (ΦW.eQ.inv.app Cδ) ≫ lamg.inv.app D0) ≫
        (ΦT.homologyIso (-1)).hom.app (G0.obj D0) := by
    apply (cancel_mono ((letI := hW₀; letI := hT₀; derivedPullbackTopHomologyIso F D0 (-1)
        (dmEtaleDiagonalCotangent_isLE hW q hq hD)).hom ≫
      (Sheaf.modulePullback _ _ F).map ((@DerivedCategory.homologyFunctorFactors _ _ _ hW₀ (-1)).hom.app Cδ))).1
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [hD_eq, ← Functor.map_comp_assoc]
    have hinv : G1.map (ΦW.eQ.inv.app Cδ) ≫ lamg.inv.app D0 ≫ lamg.hom.app D0 ≫ G1.map (ΦW.eQ.hom.app Cδ) = 𝟙 _ := by
      rw [Iso.inv_hom_id_app_assoc, ← G1.map_comp, Iso.inv_hom_id_app, G1.map_id]
    simp only [Category.assoc]
    rw [hinv]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  dsimp only [F, D0, Cδ, d] at hR_eq
  rw [reassoc_of% hL_eq]
  erw [hR_eq]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- Polymorphic helper extracting the component isomorphism `F.obj (R₀.obj K) ≅ R₁.obj K` from
`R₀ ⋙ F ≅ 𝟭 E ⋙ R₁` without unfolding `R₀` or `R₁`. -/
private def directImageReflAppIso
    {D₀ D₁ E : Type*} [Category D₀] [Category D₁] [Category E]
    {F : D₀ ⥤ D₁} {R₀ : E ⥤ D₀} {R₁ : E ⥤ D₁}
    (e : R₀ ⋙ F ≅ 𝟭 E ⋙ R₁) (K : E) :
    F.obj (R₀.obj K) ≅ R₁.obj K :=
  e.app K

/-- On identity localization comparisons, `(directImageReflAppIso (derivedDirectImageLocIso ...) Y).hom`
is the identity morphism. -/
private theorem directImageReflAppIso_refl_hom
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    (hR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (hS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)))
    (Y : @DerivedCategory _ _ _ hS) :
    (directImageReflAppIso
      (derivedDirectImageLocIso R S φ (DerivedLocComparison.refl hR) (DerivedLocComparison.refl hS))
      Y).hom = 𝟙 _ :=
  derivedDirectImageLocIso_refl_hom_app R S φ hR hS Y

/-- `derivedPullbackLocIso` and `derivedDirectImageLocIso` intertwine `ringedToposCotangentDescendedMap`
when the Čech total-site derived categories are fixed. -/
private theorem ringedToposCotangentDescendedMap_loc_comm
    {C C' D D' E E' : Type w}
    [SmallCategory.{w} C] [SmallCategory.{w} C'] [SmallCategory.{w} D] [SmallCategory.{w} D']
    [SmallCategory.{w} E] [SmallCategory.{w} E']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
    {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
    {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
    (ε : Sheaf.RingedToposMorphism R B) (ε' : Sheaf.RingedToposMorphism R' B')
    (η : Sheaf.RingedToposMorphism R R') (p : Sheaf.RingedToposMorphism B B')
    (q : Sheaf.RingedToposMorphism T T')
    (F : Sheaf.RingedToposMorphism T B) (F' : Sheaf.RingedToposMorphism T' B')
    (e : Sheaf.RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    (d : Sheaf.RingedToposMorphism.Iso (F.comp p) (q.comp F'))
    {hR₀ hR₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    {hR'₀ hR'₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))}
    (hB : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B)))
    (hB' : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B')))
    (ΦR : DerivedLocComparison hR₀ hR₁) (ΦR' : DerivedLocComparison hR'₀ hR'₁) :
    let K0 := (letI := hB; ringedToposCotangentComplex F)
    let K1 := (letI := hB'; ringedToposCotangentComplex F')
    let L0 := (letI := hR₀; letI := hB; (unboundedTotalDirectImage ε).obj K0)
    let Lη1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R R' η hR₁ hR'₁
    let ρε := derivedDirectImageLocIso R B ε ΦR (DerivedLocComparison.refl hB)
    let ρε' := derivedDirectImageLocIso R' B' ε' ΦR' (DerivedLocComparison.refl hB')
    ΦR'.equiv.functor.map
        (letI := hR₀; letI := hR'₀; letI := hB; letI := hB'
         ringedToposCotangentDescendedMap ε ε' η p q F F' e d) ≫
      (directImageReflAppIso ρε' K1).hom =
    (derivedPullbackLocIso R R' η ΦR ΦR').hom.app L0 ≫
      Lη1.map (directImageReflAppIso ρε K0).hom ≫
      (letI := hR₁; letI := hR'₁; letI := hB; letI := hB'
       ringedToposCotangentDescendedMap ε ε' η p q F F' e d) := by
  intro K0 K1 L0 Lη1 ρε ρε'
  let Lη0 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R R' η hR₀ hR'₀
  let Lε'1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R' B' ε' hR'₁ hB'
  let Lp := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ B B' p hB hB'
  let A0 : (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R B ε hR₀ hB) ⊣
      (letI := hR₀; letI := hB; unboundedTotalDirectImage ε) := by
    letI := hR₀; letI := hB; exact (Sheaf.derivedPullbackDirectImageAdjunction R B ε).derivedAdj
  let A1 : (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R B ε hR₁ hB) ⊣
      (letI := hR₁; letI := hB; unboundedTotalDirectImage ε) := by
    letI := hR₁; letI := hB; exact (Sheaf.derivedPullbackDirectImageAdjunction R B ε).derivedAdj
  let A'0 : (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R' B' ε' hR'₀ hB') ⊣
      (letI := hR'₀; letI := hB'; unboundedTotalDirectImage ε') := by
    letI := hR'₀; letI := hB'; exact (Sheaf.derivedPullbackDirectImageAdjunction R' B' ε').derivedAdj
  let A'1 : Lε'1 ⊣ (letI := hR'₁; letI := hB'; unboundedTotalDirectImage ε') := by
    letI := hR'₁; letI := hB'; exact (Sheaf.derivedPullbackDirectImageAdjunction R' B' ε').derivedAdj
  let lamEps := derivedPullbackLocIso R B ε ΦR (DerivedLocComparison.refl hB)
  let lamEps' := derivedPullbackLocIso R' B' ε' ΦR' (DerivedLocComparison.refl hB')
  let lamEta := derivedPullbackLocIso R R' η ΦR ΦR'
  apply (A'1.homEquiv (ΦR'.equiv.functor.obj (Lη0.obj L0)) K1).symm.injective
  dsimp only [ringedToposCotangentDescendedMap, directImageReflAppIso, Iso.app_hom]
  rw [(derivedDirectImageLocIso_adj R' B' ε' ΦR' (DerivedLocComparison.refl hB')).1]
  dsimp only [DerivedLocComparison.refl, CategoryTheory.Equivalence.refl, Functor.id_obj,
    Functor.id_map]
  change (A'1.homEquiv (ΦR'.equiv.functor.obj (Lη0.obj L0)) K1).symm
      (A'1.homEquiv (ΦR'.equiv.functor.obj (Lη0.obj L0)) K1 _) = _
  rw [Equiv.symm_apply_apply]
  change lamEps'.inv.app (Lη0.obj L0) ≫ _ = _
  rw [Adjunction.homEquiv_counit, Lε'1.map_comp, Lε'1.map_comp, Category.assoc, Category.assoc]
  have hsymm (X : @DerivedCategory _ _ _ hR'₁) (u : Lε'1.obj X ⟶ K1) :
      Lε'1.map (A'1.homEquiv X K1 u) ≫ A'1.counit.app K1 = u :=
    (A'1.homEquiv_counit X K1 (A'1.homEquiv X K1 u)).symm.trans (Equiv.symm_apply_apply _ _)
  change lamEps'.inv.app (Lη0.obj L0) ≫ _ =
    Lε'1.map _ ≫ Lε'1.map _ ≫ (Lε'1.map (A'1.homEquiv _ K1 _) ≫ A'1.counit.app K1)
  rw [hsymm]
  let θ0 := (letI := hR₀; letI := hR'₀; letI := hB; letI := hB'; ringedToposDerivedPullbackSquareIso ε ε' η p e)
  let θ1 := (letI := hR₁; letI := hR'₁; letI := hB; letI := hB'; ringedToposDerivedPullbackSquareIso ε ε' η p e)
  have hnatθ := θ1.hom.naturality (ρε.hom.app K0)
  dsimp only [θ1, K0, DerivedLocComparison.refl, CategoryTheory.Equivalence.refl,
    Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hnatθ
  rw [← Category.assoc (Lε'1.map (Lη1.map _)), hnatθ, Category.assoc, ← Lp.map_comp_assoc]
  have hcε : (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R B ε hR₁ hB).map
      (ρε.hom.app K0) ≫ A1.counit.app K0 = lamEps.inv.app L0 ≫ A0.counit.app K0 :=
    (derivedDirectImageLocIso_adj R B ε ΦR (DerivedLocComparison.refl hB)).2 K0
  erw [hcε]
  rw [Lp.map_comp, Category.assoc]
  have hsq : θ0.hom.app L0 ≫
      (derivedPullbackLocIso B B' p (DerivedLocComparison.refl hB) (DerivedLocComparison.refl hB')).hom.app
        ((@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R B ε hR₀ hB).obj L0) ≫
      Lp.map (lamEps.hom.app L0) =
    lamEps'.hom.app (Lη0.obj L0) ≫ Lε'1.map (lamEta.hom.app L0) ≫ θ1.hom.app (ΦR.equiv.functor.obj L0) :=
    derivedPullbackLocIso_square ε ε' η p e ΦR ΦR'
      (DerivedLocComparison.refl hB) (DerivedLocComparison.refl hB') L0
  have hLamp := derivedPullbackLocIso_refl_hom_app B B' p hB hB'
    ((@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ R B ε hR₀ hB).obj L0)
  rw [hLamp] at hsq
  erw [Category.id_comp] at hsq
  have hsq' : lamEps'.inv.app (Lη0.obj L0) ≫ θ0.hom.app L0 =
      Lε'1.map (lamEta.hom.app L0) ≫ θ1.hom.app (ΦR.equiv.functor.obj L0) ≫
        Lp.map (lamEps.inv.app L0) := by
    have h := congrArg (fun u => lamEps'.inv.app (Lη0.obj L0) ≫ u ≫ Lp.map (lamEps.inv.app L0)) hsq
    simp only [Category.assoc, ← Lp.map_comp, Iso.hom_inv_id_app, Iso.inv_hom_id_app_assoc] at h
    erw [Lp.map_id, Category.comp_id] at h
    exact h
  rw [← Category.assoc (lamEps'.inv.app _), hsq']
  simp only [Category.assoc]
  rfl

/-- Helper transporting a commutative square across codomain equalities via `eqToHom`. -/
private theorem eqToHom_loc_comm_right
    {D₀ D₁ : Type*} [Category D₀] [Category D₁]
    (F : D₀ ⥤ D₁) {X₀ Y₀ U₀ : D₀} {X₁ Y₁ U₁ : D₁}
    (h₀ : Y₀ = U₀) (h₁ : Y₁ = U₁)
    (f₀ : X₀ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁) (g₀ : X₀ ⟶ U₀) (g₁ : X₁ ⟶ U₁)
    (hf₀ : HEq f₀ g₀) (hf₁ : HEq f₁ g₁)
    (a : F.obj X₀ ⟶ X₁) (b : F.obj U₀ ⟶ U₁)
    (hcomm : F.map g₀ ≫ b = a ≫ g₁) :
    F.map f₀ ≫ eqToHom (congrArg F.obj h₀) ≫ b ≫ eqToHom h₁.symm = a ≫ f₁ := by
  subst h₀; subst h₁; cases hf₀; cases hf₁
  simpa using hcomm

/-- Helper transporting a pullback-direct-image commutative square across source and target
equalities via `eqToHom`. -/
private theorem eqToHom_loc_comm_both
    {D₀ D₁ E₀ E₁ : Type*} [Category D₀] [Category D₁] [Category E₀] [Category E₁]
    (F : D₀ ⥤ D₁) (G : E₀ ⥤ E₁) (L₀ : D₀ ⥤ E₀) (L₁ : D₁ ⥤ E₁)
    {X₀ U₀ : D₀} {X₁ U₁ : D₁} {Y₀ V₀ : E₀} {Y₁ V₁ : E₁}
    (hX₀ : X₀ = U₀) (hX₁ : X₁ = U₁) (hY₀ : Y₀ = V₀) (hY₁ : Y₁ = V₁)
    (f₀ : L₀.obj X₀ ⟶ Y₀) (f₁ : L₁.obj X₁ ⟶ Y₁)
    (g₀ : L₀.obj U₀ ⟶ V₀) (g₁ : L₁.obj U₁ ⟶ V₁)
    (hf₀ : HEq f₀ g₀) (hf₁ : HEq f₁ g₁)
    (lam : L₀ ⋙ G ⟶ F ⋙ L₁)
    (ρX : F.obj U₀ ⟶ U₁) (ρY : G.obj V₀ ⟶ V₁)
    (hcomm : G.map g₀ ≫ ρY = lam.app U₀ ≫ L₁.map ρX ≫ g₁) :
    G.map f₀ ≫ eqToHom (congrArg G.obj hY₀) ≫ ρY ≫ eqToHom hY₁.symm =
      lam.app X₀ ≫ L₁.map (eqToHom (congrArg F.obj hX₀) ≫ ρX ≫ eqToHom hX₁.symm) ≫ f₁ := by
  subst hX₀; subst hX₁; subst hY₀; subst hY₁; cases hf₀; cases hf₁
  simpa using hcomm

/-- `derivedDirectImageLocIso` and `eQ` intertwine `ringedToposCotangentAugmentationMate`
when the target Čech derived category is fixed. -/
private theorem ringedToposCotangentAugmentationMate_loc_comm
    {C D C' D' : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    [SmallCategory.{w} C'] [SmallCategory.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (f' : Sheaf.RingedToposMorphism R' S')
    (h : Sheaf.RingedToposMorphism R R') (g : Sheaf.RingedToposMorphism S S')
    (q : Sheaf.RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {hS₀ hS₁ : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (hS' : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S')))
    (ΦS : DerivedLocComparison hS₀ hS₁) :
    let K' := (letI := hS'; ringedToposCotangentComplex f')
    let ρg := derivedDirectImageLocIso S S' g ΦS (DerivedLocComparison.refl hS')
    ΦS.equiv.functor.map (letI := hS₀; letI := hS'; ringedToposCotangentAugmentationMate f f' h g q) ≫
      (directImageReflAppIso ρg K').hom =
    ΦS.eQ.hom.app (cotangentCochainComplexOfSheafMap.{w} f.structureMap) ≫
      (letI := hS₁; letI := hS'; ringedToposCotangentAugmentationMate f f' h g q) := by
  intro K' ρg
  have hmate0 := by letI := hS₀; letI := hS'; exact ringedToposCotangentAugmentationMate_def f f' h g q
  have hmate1 := by letI := hS₁; letI := hS'; exact ringedToposCotangentAugmentationMate_def f f' h g q
  rw [hmate0, hmate1]
  let Lg1 := @Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ S S' g hS₁ hS'
  let A1 : Lg1 ⊣ (letI := hS₁; letI := hS'; unboundedTotalDirectImage g) := by
    letI := hS₁; letI := hS'; exact (Sheaf.derivedPullbackDirectImageAdjunction S S' g).derivedAdj
  dsimp only [directImageReflAppIso, Iso.app_hom]
  rw [(derivedDirectImageLocIso_adj S S' g ΦS (DerivedLocComparison.refl hS')).1]
  apply (A1.homEquiv _ K').symm.injective
  dsimp only [DerivedLocComparison.refl, CategoryTheory.Equivalence.refl, Functor.id_obj,
    Functor.id_map]
  change (A1.homEquiv _ K').symm (A1.homEquiv _ K' _) = _
  rw [Equiv.symm_apply_apply]
  have hnat : (A1.homEquiv (ΦS.equiv.functor.obj (letI := hS₀; ringedToposCotangentComplex f)) K').symm
        (ΦS.eQ.hom.app (cotangentCochainComplexOfSheafMap.{w} f.structureMap) ≫
          A1.homEquiv _ K' (letI := hS₁; letI := hS'; ringedToposCotangentBaseChange f f' h g q)) =
    Lg1.map (ΦS.eQ.hom.app (cotangentCochainComplexOfSheafMap.{w} f.structureMap)) ≫
      (letI := hS₁; letI := hS'; ringedToposCotangentBaseChange f f' h g q) := by
    rw [Adjunction.homEquiv_counit, Lg1.map_comp, Category.assoc, ← Adjunction.homEquiv_counit,
      Equiv.symm_apply_apply]
  change _ = (A1.homEquiv (ΦS.equiv.functor.obj (letI := hS₀; ringedToposCotangentComplex f)) K').symm
    (ΦS.eQ.hom.app (cotangentCochainComplexOfSheafMap.{w} f.structureMap) ≫
      A1.homEquiv _ K' (letI := hS₁; letI := hS'; ringedToposCotangentBaseChange f f' h g q))
  rw [hnat]
  have hbc :
      (letI := hS₀; letI := hS'; ringedToposCotangentBaseChange f f' h g q) =
    (derivedPullbackLocIso S S' g ΦS (DerivedLocComparison.refl hS')).hom.app
        (letI := hS₀; ringedToposCotangentComplex f) ≫
      Lg1.map (ΦS.eQ.hom.app (cotangentCochainComplexOfSheafMap.{w} f.structureMap)) ≫
      (letI := hS₁; letI := hS'; ringedToposCotangentBaseChange f f' h g q) := by
    have h := derivedPullbackLocIso_cotangentBaseChange f f' h g q ΦS (DerivedLocComparison.refl hS')
    dsimp only at h
    rw [DerivedLocComparison.eQ_refl_hom_app] at h
    erw [Category.comp_id] at h
    exact h
  erw [hbc, Iso.inv_hom_id_app_assoc]

/-- Unfolding equality identifying `RelativeDmCotangentPresentation.cotangentObject` with the
derived direct image of the Čech-site cotangent complex, via
`ofRingedTopos_eq_unboundedTotalDirectImage_obj`. -/
private theorem dmCotangentObject_eq_directImage
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := X) (S := S) f)
    (hX₀ : HasDerivedCategory.{1} (Modules X)) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let diagram := representedSmoothCech X hX.isAlgebraicStack A.source
    let hCech := cechSiteHasDerivedCategory diagram
    let d := presentationCechMap hX hS A
    let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    @RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₀ =
      (letI := hX₀; letI := hCech;
        (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} φ)) := by
  intro idX hIdX ε diagram hCech d φ
  letI := hX₀
  letI := hCech
  exact relativeCotangentDescentObject.ofRingedTopos_eq_unboundedTotalDirectImage_obj φ ε

/-- Existence of the canonical localization comparison isomorphism on
`RelativeDmCotangentPresentation.cotangentObject`, together with its `eqToHom` characterization. -/
private theorem dmCotangentObjLocIso_exists
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := X) (S := S) f)
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    (ΦX : DerivedLocComparison hX₀ hX₁) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let diagram := representedSmoothCech X hX.isAlgebraicStack A.source
    let hCech := cechSiteHasDerivedCategory diagram
    let d := presentationCechMap hX hS A
    let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    let K := (letI := hCech; ringedToposCotangentComplex.{1} φ)
    let ρε := derivedDirectImageLocIso _ _ ε ΦX (DerivedLocComparison.refl hCech)
    ∃ e : ΦX.equiv.functor.obj (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₀) ≅
        @RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₁,
      e.hom =
        eqToHom (congrArg ΦX.equiv.functor.obj (dmCotangentObject_eq_directImage hX hS A hX₀)) ≫
          (directImageReflAppIso ρε K).hom ≫
          eqToHom (dmCotangentObject_eq_directImage hX hS A hX₁).symm := by
  intro idX hIdX ε diagram hCech d φ K ρε
  let h0 := dmCotangentObject_eq_directImage hX hS A hX₀
  let h1 := dmCotangentObject_eq_directImage hX hS A hX₁
  exact ⟨eqToIso (congrArg ΦX.equiv.functor.obj h0) ≪≫
    directImageReflAppIso ρε K ≪≫ eqToIso h1.symm, rfl⟩

/-- Canonical localization comparison isomorphism on `RelativeDmCotangentPresentation.cotangentObject`,
transported from `derivedDirectImageLocIso` via `dmCotangentObject_eq_directImage`. -/
private def dmCotangentObjLocIso
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := X) (S := S) f)
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    (ΦX : DerivedLocComparison hX₀ hX₁) :
    ΦX.equiv.functor.obj (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₀) ≅
      @RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₁ :=
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
  let diagram := representedSmoothCech X hX.isAlgebraicStack A.source
  let hCech := cechSiteHasDerivedCategory diagram
  let d := presentationCechMap hX hS A
  let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let K := (letI := hCech; ringedToposCotangentComplex.{1} φ)
  let ρε := derivedDirectImageLocIso _ _ ε ΦX (DerivedLocComparison.refl hCech)
  let h0 := dmCotangentObject_eq_directImage hX hS A hX₀
  let h1 := dmCotangentObject_eq_directImage hX hS A hX₁
  eqToIso (congrArg ΦX.equiv.functor.obj h0) ≪≫
    directImageReflAppIso ρε K ≪≫ eqToIso h1.symm

/-- Characterization of `(dmCotangentObjLocIso hX hS A ΦX).hom` via `eqToHom` and
`derivedDirectImageLocIso`. -/
private theorem dmCotangentObjLocIso_hom_eq
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := X) (S := S) f)
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    (ΦX : DerivedLocComparison hX₀ hX₁) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let diagram := representedSmoothCech X hX.isAlgebraicStack A.source
    let hCech := cechSiteHasDerivedCategory diagram
    let d := presentationCechMap hX hS A
    let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    let K := (letI := hCech; ringedToposCotangentComplex.{1} φ)
    let ρε := derivedDirectImageLocIso _ _ ε ΦX (DerivedLocComparison.refl hCech)
    (dmCotangentObjLocIso hX hS A ΦX).hom =
      eqToHom (congrArg ΦX.equiv.functor.obj (dmCotangentObject_eq_directImage hX hS A hX₀)) ≫
        (directImageReflAppIso ρε K).hom ≫
        eqToHom (dmCotangentObject_eq_directImage hX hS A hX₁).symm := by
  intro idX hIdX ε diagram hCech d φ K ρε
  rfl

/-- On the identity localization comparison, `dmCotangentObjLocIso` has identity morphism. -/
private theorem dmCotangentObjLocIso_refl
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := X) (S := S) f)
    (hX₀ : HasDerivedCategory.{1} (Modules X)) :
    (dmCotangentObjLocIso hX hS A (DerivedLocComparison.refl hX₀)).hom = 𝟙 _ := by
  rw [dmCotangentObjLocIso_hom_eq]
  let d := presentationCechMap hX hS A
  let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let hCech := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack A.source)
  let K := (letI := hCech; ringedToposCotangentComplex.{1} φ)
  have hρ := directImageReflAppIso_refl_hom _ _
    (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX)
    hX₀ hCech K
  rw [hρ]
  dsimp only [DerivedLocComparison.refl, CategoryTheory.Equivalence.refl, Functor.id_obj]
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- Single-localization heterogeneous equality between `dmCotangentPresentationIso.hom` and its
augmentation mate. -/
private theorem dmCotangentPresentationIso_hom_heq_mate
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    (hX₀ : HasDerivedCategory.{1} (Modules X))
    (δ' : Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism f hS hX).comp
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) B.source hX))
      ((relativeCotangentAugmentation hS.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) B.base hS).comp
        (SimplicialSpaceEtaleSite.ringedToposMorphism (presentationCechMap hX hS.isAlgebraicStack B)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
            (presentationCechMap hX hS.isAlgebraicStack B)))))
    (he : (@dmCotangentPresentationComparison_exists X S hX hS f B hX₀).choose.hom =
      (letI := hX₀
       letI := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack B.source)
       ringedToposCotangentAugmentationMate.{1}
         (inducedEtaleRingedToposMorphism f hS hX)
         (SimplicialSpaceEtaleSite.ringedToposMorphism (presentationCechMap hX hS.isAlgebraicStack B)
           (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
             (presentationCechMap hX hS.isAlgebraicStack B)))
         (relativeCotangentAugmentation hS.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
           (stackIdentity_isRepresentable S) B.base hS)
         (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
           (stackIdentity_isRepresentable X) B.source hX)
         δ')) :
    HEq (@dmCotangentPresentationIso X S hX hS f B hX₀).hom
      (letI := hX₀
       letI := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack B.source)
       ringedToposCotangentAugmentationMate.{1}
         (inducedEtaleRingedToposMorphism f hS hX)
         (SimplicialSpaceEtaleSite.ringedToposMorphism (presentationCechMap hX hS.isAlgebraicStack B)
           (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism
             (presentationCechMap hX hS.isAlgebraicStack B)))
         (relativeCotangentAugmentation hS.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
           (stackIdentity_isRepresentable S) B.base hS)
         (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
           (stackIdentity_isRepresentable X) B.source hX)
         δ') :=
  heq_of_eq he

/-- Both localizations of `dmCotangentPresentationIso.hom` are realized by the same
ringed-topos augmentation comparison `δ'`. -/
private theorem dmCotangentPresentationIso_exists_unique_mate
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    (hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)) :
    let g := inducedEtaleRingedToposMorphism f hS hX
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX B.source hX
    let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idS hIdS B.base hS
    let hCech := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack B.source)
    let d := presentationCechMap hX hS.isAlgebraicStack B
    let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    ∃ δ' : Sheaf.RingedToposMorphism.Iso (g.comp ε) (ε'.comp φ),
      HEq (@dmCotangentPresentationIso X S hX hS f B hX₀).hom
        (letI := hX₀; letI := hCech; ringedToposCotangentAugmentationMate.{1} g φ ε' ε δ') ∧
      HEq (@dmCotangentPresentationIso X S hX hS f B hX₁).hom
        (letI := hX₁; letI := hCech; ringedToposCotangentAugmentationMate.{1} g φ ε' ε δ') := by
  intro g idX idS hIdX hIdS ε ε' hCech d φ
  let cell : f ≫ idS ≅ idX ≫ f :=
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).symm
  obtain ⟨q0, pts0, δ0, δ0', hα0, hrep0, he0⟩ :=
    (@dmCotangentPresentationComparison_exists X S hX hS f B hX₀).choose_spec
  obtain ⟨q1, pts1, δ1, δ1', hα1, hrep1, he1⟩ :=
    (@dmCotangentPresentationComparison_exists X S hX hS f B hX₁).choose_spec
  have hq : q0 = q1 :=
    (relativeCechSquareHasPoints_unique hS.isAlgebraicStack hX.isAlgebraicStack idS idX
      hIdS hIdX f f cell B.base B.source B.chartMap B.chartComm pts0 pts1).2
  subst hq
  have hδ : δ0 = δ1 :=
    relativeCechSquareAugmentationOnRepresentables_unique hS hX
      hS.isAlgebraicStack hX.isAlgebraicStack idS idX hIdS hIdX f f cell
      B.base B.source B.chartMap B.chartComm pts0 hrep0 hrep1
  have hδ' : δ0' = δ1' := Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq δ0' δ1' (by rw [hα0, hα1, hδ])
  subst hδ'
  exact ⟨δ0', dmCotangentPresentationIso_hom_heq_mate hX hS f B hX₀ δ0' he0,
    dmCotangentPresentationIso_hom_heq_mate hX hS f B hX₁ δ0' he1⟩

/-- `dmCotangentObjLocIso` and `ΦX.eQ` intertwine `dmCotangentPresentationIso`. -/
private theorem dmCotangentPresentationIso_loc_comm
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    (ΦX : DerivedLocComparison hX₀ hX₁) :
    let g := inducedEtaleRingedToposMorphism f hS hX
    ΦX.equiv.functor.map (@dmCotangentPresentationIso X S hX hS f B hX₀).hom ≫
      (dmCotangentObjLocIso hX hS.isAlgebraicStack B ΦX).hom =
    ΦX.eQ.hom.app (cotangentCochainComplexOfSheafMap.{1} g.structureMap) ≫
      (@dmCotangentPresentationIso X S hX hS f B hX₁).hom := by
  intro g
  obtain ⟨δ', he0, he1⟩ := dmCotangentPresentationIso_exists_unique_mate hX hS f B hX₀ hX₁
  rw [dmCotangentObjLocIso_hom_eq hX hS.isAlgebraicStack B ΦX]
  exact eqToHom_loc_comm_right ΦX.equiv.functor
    (dmCotangentObject_eq_directImage hX hS.isAlgebraicStack B hX₀)
    (dmCotangentObject_eq_directImage hX hS.isAlgebraicStack B hX₁)
    _ _ _ _ he0 he1
    (ΦX.eQ.hom.app (cotangentCochainComplexOfSheafMap.{1} g.structureMap)) _
    (ringedToposCotangentAugmentationMate_loc_comm g _ _ _ δ' _ ΦX)

/-- Single-localization heterogeneous equality between
`RelativeDmCotangentPresentationMap.cotangentMap` and `ringedToposCotangentDescendedMap`. -/
private theorem relativeDmCotangentPresentationMap_cotangentMap_heq
    {X S X' S' : StackInGroupoids.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hX₀ : HasDerivedCategory.{1} (Modules X))
    (hX'₀ : HasDerivedCategory.{1} (Modules X')) :
    let hCech := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack A.source)
    let hCech' := cechSiteHasDerivedCategory (representedSmoothCech X' hX'.isAlgebraicStack A'.source)
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) h).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let H := P.totalSquares hX hX' hS hS'
    let d := presentationCechMap hX hS A
    let d' := presentationCechMap hX' hS' A'
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
    let pM := SimplicialSpaceEtaleSite.ringedToposMorphism p
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p)
    let qM := SimplicialSpaceEtaleSite.ringedToposMorphism q
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q)
    let dM := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    let d'M := SimplicialSpaceEtaleSite.ringedToposMorphism d'
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d')
    let eSq := H.2.choose_spec.choose_spec.choose
    let dSq := H.1.choose_spec.choose
    let gM := inducedEtaleRingedToposMorphism g hX hX'
    HEq
      (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ P hX hX' hS hS' hX₀ hX'₀)
      (letI := hX₀; letI := hX'₀; letI := hCech; letI := hCech'
       ringedToposCotangentDescendedMap ε ε' gM pM qM dM d'M eSq dSq) :=
  heq_of_eq (@RelativeDmCotangentPresentationMap.cotangentMap_def _ _ _ _ _ _ _ _ _ _ _ P hX hX' hS hS' hX₀ hX'₀)

/-- Instantiation of `ringedToposCotangentDescendedMap_loc_comm` to the simplicial Čech data of a
`RelativeDmCotangentPresentationMap`. -/
private theorem relativeDmCotangentPresentationMap_descended_loc_comm
    {X S X' S' : StackInGroupoids.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    {hX'₀ hX'₁ : HasDerivedCategory.{1} (Modules X')}
    (ΦX : DerivedLocComparison hX₀ hX₁) (ΦX' : DerivedLocComparison hX'₀ hX'₁) :
    let hCech := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack A.source)
    let hCech' := cechSiteHasDerivedCategory (representedSmoothCech X' hX'.isAlgebraicStack A'.source)
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) h).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let H := P.totalSquares hX hX' hS hS'
    let d := presentationCechMap hX hS A
    let d' := presentationCechMap hX' hS' A'
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
    let pM := SimplicialSpaceEtaleSite.ringedToposMorphism p
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p)
    let qM := SimplicialSpaceEtaleSite.ringedToposMorphism q
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q)
    let dM := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    let d'M := SimplicialSpaceEtaleSite.ringedToposMorphism d'
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d')
    let eSq := H.2.choose_spec.choose_spec.choose
    let dSq := H.1.choose_spec.choose
    let gM := inducedEtaleRingedToposMorphism g hX hX'
    let K0 := (letI := hCech; ringedToposCotangentComplex.{1} dM)
    let K1 := (letI := hCech'; ringedToposCotangentComplex.{1} d'M)
    let L0 := (letI := hX₀; letI := hCech; (unboundedTotalDirectImage ε).obj K0)
    let Lg1 := @dmStackDerivedPullback _ _ g hX hX' hX₁ hX'₁
    let ρε := derivedDirectImageLocIso _ _ ε ΦX (DerivedLocComparison.refl hCech)
    let ρε' := derivedDirectImageLocIso _ _ ε' ΦX' (DerivedLocComparison.refl hCech')
    ΦX'.equiv.functor.map
        (letI := hX₀; letI := hX'₀; letI := hCech; letI := hCech'
         ringedToposCotangentDescendedMap ε ε' gM pM qM dM d'M eSq dSq) ≫
      (directImageReflAppIso ρε' K1).hom =
    (derivedPullbackLocIso _ _ gM ΦX ΦX').hom.app L0 ≫
      Lg1.map (directImageReflAppIso ρε K0).hom ≫
      (letI := hX₁; letI := hX'₁; letI := hCech; letI := hCech'
       ringedToposCotangentDescendedMap ε ε' gM pM qM dM d'M eSq dSq) :=
  ringedToposCotangentDescendedMap_loc_comm _ _ _ _ _ _ _ _ _ _ _ ΦX ΦX'

/-- `derivedPullbackLocIso` and `dmCotangentObjLocIso` intertwine
`RelativeDmCotangentPresentationMap.cotangentMap`. -/
private theorem relativeDmCotangentPresentationMap_cotangentMap_loc_comm
    {X S X' S' : StackInGroupoids.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    {hX'₀ hX'₁ : HasDerivedCategory.{1} (Modules X')}
    (ΦX : DerivedLocComparison hX₀ hX₁) (ΦX' : DerivedLocComparison hX'₀ hX'₁) :
    let Lg1 := @dmStackDerivedPullback _ _ g hX hX' hX₁ hX'₁
    ΦX'.equiv.functor.map
        (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ P hX hX' hS hS' hX₀ hX'₀) ≫
      (dmCotangentObjLocIso hX' hS' A' ΦX').hom =
    (derivedPullbackLocIso _ _ (inducedEtaleRingedToposMorphism g hX hX') ΦX ΦX').hom.app
        (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₀) ≫
      Lg1.map ((dmCotangentObjLocIso hX hS A ΦX).hom) ≫
      (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ P hX hX' hS hS' hX₁ hX'₁) := by
  intro Lg1
  have hdef0 := relativeDmCotangentPresentationMap_cotangentMap_heq P hX hX' hS hS' hX₀ hX'₀
  have hdef1 := relativeDmCotangentPresentationMap_cotangentMap_heq P hX hX' hS hS' hX₁ hX'₁
  have hcomm := relativeDmCotangentPresentationMap_descended_loc_comm P hX hX' hS hS' ΦX ΦX'
  rw [dmCotangentObjLocIso_hom_eq hX' hS' A' ΦX', dmCotangentObjLocIso_hom_eq hX hS A ΦX]
  exact eqToHom_loc_comm_both ΦX.equiv.functor ΦX'.equiv.functor
    (@dmStackDerivedPullback _ _ g hX hX' hX₀ hX'₀) Lg1
    (dmCotangentObject_eq_directImage hX hS A hX₀)
    (dmCotangentObject_eq_directImage hX hS A hX₁)
    (dmCotangentObject_eq_directImage hX' hS' A' hX'₀)
    (dmCotangentObject_eq_directImage hX' hS' A' hX'₁)
    _ _ _ _ hdef0 hdef1
    (derivedPullbackLocIso _ _ (inducedEtaleRingedToposMorphism g hX hX') ΦX ΦX').hom
    _ _ hcomm

/-- `derivedPullbackLocIso` and `dmCotangentObjLocIso` intertwine `RelativeDmCotangentDescent`. -/
private theorem relativeDmCotangentDescent_loc_comm
    {X S X' S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    {hX'₀ hX'₁ : HasDerivedCategory.{1} (Modules X')}
    (ΦX : DerivedLocComparison hX₀ hX₁) (ΦX' : DerivedLocComparison hX'₀ hX'₁) :
    let Lg1 := @dmStackDerivedPullback _ _ g hX hX' hX₁ hX'₁
    ΦX'.equiv.functor.map
        (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f' g h e A A' hX₀ hX'₀).val ≫
      (dmCotangentObjLocIso hX' hS' A' ΦX').hom =
    (derivedPullbackLocIso _ _ (inducedEtaleRingedToposMorphism g hX hX') ΦX ΦX').hom.app
        (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A hX₀) ≫
      Lg1.map ((dmCotangentObjLocIso hX hS A ΦX).hom) ≫
      (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f' g h e A A' hX₁ hX'₁).val := by
  intro Lg1
  let H := relativeDmCotangentCommonRefinement A A' g h e
  let B := H.choose
  let P := H.choose_spec.1.some
  let Q := H.choose_spec.2.choose
  letI : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
  have hP := relativeDmCotangentPresentationMap_cotangentMap_loc_comm P hX hX' hS hS' ΦX ΦX'
  have hQ := relativeDmCotangentPresentationMap_cotangentMap_loc_comm Q hX' hX' hS' hS' ΦX' ΦX'
  have hIdIso :
      ΦX'.equiv.functor.map
          ((@dmDerivedPullbackIdentityIso X' hX' hX'₀).inv.app
            (@RelativeDmCotangentPresentation.cotangentObject X' S' f' hX' hS' A' hX'₀)) ≫
        (derivedPullbackLocIso _ _ (inducedEtaleRingedToposMorphism (𝟙 X'.toSchPseudofunctor) hX' hX') ΦX' ΦX').hom.app
          (@RelativeDmCotangentPresentation.cotangentObject X' S' f' hX' hS' A' hX'₀) =
      (@dmDerivedPullbackIdentityIso X' hX' hX'₁).inv.app
          (ΦX'.equiv.functor.obj (@RelativeDmCotangentPresentation.cotangentObject X' S' f' hX' hS' A' hX'₀)) := by
    let Z := @RelativeDmCotangentPresentation.cotangentObject X' S' f' hX' hS' A' hX'₀
    let Fid := inducedEtaleRingedToposMorphism (𝟙 X'.toSchPseudofunctor) hX' hX'
    let Iid := Sheaf.RingedToposMorphism.id (structureSheafCommRing X'.toSchPseudofunctor)
    have hF0 := (by letI := hX'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := structureSheafCommRing X'.toSchPseudofunctor) (S := structureSheafCommRing X'.toSchPseudofunctor) Fid)
    have hF1 := (by letI := hX'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := structureSheafCommRing X'.toSchPseudofunctor) (S := structureSheafCommRing X'.toSchPseudofunctor) Fid)
    have hI0 := (by letI := hX'₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := structureSheafCommRing X'.toSchPseudofunctor) (S := structureSheafCommRing X'.toSchPseudofunctor) Iid)
    have hI1 := (by letI := hX'₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := structureSheafCommRing X'.toSchPseudofunctor) (S := structureSheafCommRing X'.toSchPseudofunctor) Iid)
    letI := hF0.choose; letI := hF0.choose_spec; letI := hF1.choose_spec
    letI := hI0.choose; letI := hI0.choose_spec; letI := hI1.choose_spec
    have hhom : ΦX'.equiv.functor.map ((@dmDerivedPullbackIdentityIso X' hX' hX'₀).hom.app Z) =
        (derivedPullbackLocIso _ _ Fid ΦX' ΦX').hom.app Z ≫
          (@dmDerivedPullbackIdentityIso X' hX' hX'₁).hom.app (ΦX'.equiv.functor.obj Z) := by
      have heq0 := by letI := hX'₀; exact dmDerivedPullbackIdentityIso_eq hX'
      have heq1 := by letI := hX'₁; exact dmDerivedPullbackIdentityIso_eq hX'
      rw [heq0, heq1]
      dsimp only [Iso.trans_hom, NatTrans.comp_app]
      rw [ΦX'.equiv.functor.map_comp,
        derivedPullbackLocIso_id (structureSheafCommRing X'.toSchPseudofunctor) ΦX' Z,
        ← Category.assoc, derivedPullbackLocIso_twoIso _ _ (etaleRingedToposIdentityIso X' hX') ΦX' ΦX' Z,
        Category.assoc]
      rfl
    have h1 := congrArg (fun u => ΦX'.equiv.functor.map ((@dmDerivedPullbackIdentityIso X' hX' hX'₀).inv.app Z) ≫
      u ≫ (@dmDerivedPullbackIdentityIso X' hX' hX'₁).inv.app (ΦX'.equiv.functor.obj Z)) hhom
    simp only [Category.assoc, Iso.hom_inv_id_app,
      ← ΦX'.equiv.functor.map_comp_assoc, Iso.inv_hom_id_app, ΦX'.equiv.functor.map_id,
      Category.id_comp] at h1
    erw [Category.comp_id] at h1
    exact h1.symm
  let r0 := (@dmDerivedPullbackIdentityIso X' hX' hX'₀).inv.app
      (@RelativeDmCotangentPresentation.cotangentObject X' S' f' hX' hS' A' hX'₀) ≫
    (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ Q hX' hX' hS' hS' hX'₀ hX'₀)
  let r1 := (@dmDerivedPullbackIdentityIso X' hX' hX'₁).inv.app
      (@RelativeDmCotangentPresentation.cotangentObject X' S' f' hX' hS' A' hX'₁) ≫
    (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ Q hX' hX' hS' hS' hX'₁ hX'₁)
  letI : IsIso (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ Q hX' hX' hS' hS' hX'₀ hX'₀) := by
    letI := hX'₀; exact relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hX' hS'
  letI : IsIso (@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ Q hX' hX' hS' hS' hX'₁ hX'₁) := by
    letI := hX'₁; exact relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hX' hS'
  letI : IsIso r0 := by dsimp only [r0]; infer_instance
  letI : IsIso r1 := by dsimp only [r1]; infer_instance
  have hr : ΦX'.equiv.functor.map r0 ≫ (dmCotangentObjLocIso hX' hS' B ΦX').hom =
      (dmCotangentObjLocIso hX' hS' A' ΦX').hom ≫ r1 := by
    dsimp only [r0, r1]
    rw [ΦX'.equiv.functor.map_comp, Category.assoc, hQ, reassoc_of% hIdIso]
    have hnatId := (@dmDerivedPullbackIdentityIso X' hX' hX'₁).inv.naturality
      ((dmCotangentObjLocIso hX' hS' A' ΦX').hom)
    dsimp only [Functor.id_map] at hnatId
    erw [← reassoc_of% hnatId]
  have hrinv : ΦX'.equiv.functor.map (inv r0) ≫ (dmCotangentObjLocIso hX' hS' A' ΦX').hom =
      (dmCotangentObjLocIso hX' hS' B ΦX').hom ≫ inv r1 := by
    apply (cancel_mono r1).1
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hr,
      ← Category.assoc, ← ΦX'.equiv.functor.map_comp, IsIso.inv_hom_id, ΦX'.equiv.functor.map_id,
      Category.id_comp]
  change ΦX'.equiv.functor.map
      ((@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ P hX hX' hS hS' hX₀ hX'₀) ≫ inv r0) ≫
    (dmCotangentObjLocIso hX' hS' A' ΦX').hom =
    (derivedPullbackLocIso _ _ (inducedEtaleRingedToposMorphism g hX hX') ΦX ΦX').hom.app _ ≫
      Lg1.map ((dmCotangentObjLocIso hX hS A ΦX).hom) ≫
      ((@RelativeDmCotangentPresentationMap.cotangentMap _ _ _ _ _ _ _ _ _ _ _ P hX hX' hS hS' hX₁ hX'₁) ≫ inv r1)
  rw [ΦX'.equiv.functor.map_comp, Category.assoc, hrinv, reassoc_of% hP]

/-- `derivedPullbackLocIso` and `eQ` intertwine `dmSquareZeroCotangentMap`. -/
private theorem dmSquareZeroCotangentMap_loc_comm
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {T T' : Scheme.{0}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    {hX₀ hX₁ : HasDerivedCategory.{1} (Modules X)}
    {hT₀ hT₁ : HasDerivedCategory.{1} (Modules (schemeStack T))}
    (ΦX : DerivedLocComparison hX₀ hX₁) (ΦT : DerivedLocComparison hT₀ hT₁) :
    let gM := inducedEtaleRingedToposMorphism g hX (SDM T)
    let pM := inducedEtaleRingedToposMorphism p hS hX
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let Cp := cotangentCochainComplexOfSheafMap.{1} pM.structureMap
    let Ci := cotangentCochainComplexOfSheafMap.{1} iM.structureMap
    let Lg1 := @dmStackDerivedPullback _ _ g hX (SDM T) hX₁ hT₁
    ΦT.equiv.functor.map (@dmSquareZeroCotangentMap X S hX hS T T' i p g h' γ A B hX₀ hT₀) ≫
      ΦT.eQ.hom.app Ci =
    (derivedPullbackLocIso _ _ gM ΦX ΦT).hom.app (@dmEtaleCotangentComplex X S p hX hS hX₀) ≫
      Lg1.map (ΦX.eQ.hom.app Cp) ≫
      (@dmSquareZeroCotangentMap X S hX hS T T' i p g h' γ A B hX₁ hT₁) := by
  intro gM pM iM Cp Ci Lg1
  rw [@dmSquareZeroCotangentMap_def X S hX hS T T' i p g h' γ A B hX₀ hT₀,
    @dmSquareZeroCotangentMap_def X S hX hS T T' i p g h' γ A B hX₁ hT₁]
  simp only [ΦT.equiv.functor.map_comp, Category.assoc]
  have hB := dmCotangentPresentationIso_loc_comm (X := schemeStack T) (S := schemeStack T')
    (SDM T) (SDM T') (schemeStackMap i) B ΦT
  have hB_inv :
      ΦT.equiv.functor.map (@schemeCotangentPresentationIso T T' i B hT₀).inv ≫ ΦT.eQ.hom.app Ci =
        (dmCotangentObjLocIso (X := schemeStack T) (S := schemeStack T')
            (SDM T) (SDM T').isAlgebraicStack B ΦT).hom ≫
          (@schemeCotangentPresentationIso T T' i B hT₁).inv := by
    have h := congrArg (fun u => ΦT.equiv.functor.map (@schemeCotangentPresentationIso T T' i B hT₀).inv ≫
      u ≫ (@schemeCotangentPresentationIso T T' i B hT₁).inv) hB
    simp only [schemeCotangentPresentationIso, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← ΦT.equiv.functor.map_comp_assoc, Iso.inv_hom_id, ΦT.equiv.functor.map_id,
      Category.id_comp] at h
    exact h.symm
  rw [hB_inv]
  have hDesc := relativeDmCotangentDescent_loc_comm (X' := schemeStack T) (S' := schemeStack T')
    hX (SDM T) hS.isAlgebraicStack (SDM T').isAlgebraicStack
    p (schemeStackMap i) g h' γ A B ΦX ΦT
  rw [reassoc_of% hDesc]
  have hnatLam := (derivedPullbackLocIso _ _ gM ΦX ΦT).hom.naturality
    (@dmCotangentPresentationIso X S hX hS p A hX₀).hom
  dsimp only [Functor.comp_map, gM, dmStackDerivedPullback] at hnatLam ⊢
  rw [← Category.assoc (ΦT.equiv.functor.map _), hnatLam, Category.assoc,
    ← Functor.map_comp_assoc]
  have hA := dmCotangentPresentationIso_loc_comm hX hS p A ΦX
  rw [hA, Functor.map_comp, Category.assoc]
  rfl

/-- Shared base-change localization compatibility for `e.hom ≫ K.2` on `F.obj L`. -/
private theorem bfLiftChangeLocalization_baseL
    {X B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B)
    (hM : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    {hX₀ : HasDerivedCategory.{1} (Modules X)}
    {T T' : Scheme.{0}} (i : T ⟶ T')
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
    {hY₀ hY₁ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))}
    {hT₀ hT₁ : HasDerivedCategory.{1} (Modules (schemeStack T))}
    (ΦY : DerivedLocComparison hY₀ hY₁) (ΦT : DerivedLocComparison hT₀ hT₁) :
    let Y := twoFibreProductStack p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1
    let t := squareZeroBaseChangedPoint i p g h' γ
    let L := @RelativeDmCotangentPresentation.cotangentObject X B p hM hB I hX₀
    let G₁ := @dmStackDerivedPullback Y (schemeStack T) t.1 hY (SDM T) hY₁ hT₁
    let e₀ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₀ hT₀).choose
    let e₁ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₁ hT₁).choose
    let K₀ := @squareZeroBaseChangedCotangent X B hM.isAlgebraicStack hB T T' i p hp g h' γ I C hY₀ hT₀
    let K₁ := @squareZeroBaseChangedCotangent X B hM.isAlgebraicStack hB T T' i p hp g h' γ I C hY₁ hT₁
    let gM := inducedEtaleRingedToposMorphism g hM (SDM T)
    let tM := inducedEtaleRingedToposMorphism t.1 hY (SDM T)
    let qM := inducedEtaleRingedToposMorphism q (SDM T') hY
    let Cq := cotangentCochainComplexOfSheafMap.{1} qM.structureMap
    let ΦX : DerivedLocComparison hX₀ hX₀ := DerivedLocComparison.refl hX₀
    let lamg := derivedPullbackLocIso _ _ gM ΦX ΦT
    let lamt := derivedPullbackLocIso _ _ tM ΦY ΦT
    lamg.hom.app L ≫ (e₁.hom ≫ K₁.2) =
      ΦT.equiv.functor.map (e₀.hom ≫ K₀.2) ≫
        lamt.hom.app (@dmEtaleCotangentComplex Y (schemeStack T') q hY (SDM T') hY₀) ≫
        G₁.map (ΦY.eQ.hom.app Cq) := by
  intro Y q hY t L G₁ e₀ e₁ K₀ K₁ gM tM qM Cq ΦX lamg lamt
  let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p h'
  let R₀ := @dmStackDerivedPullback X Y r hM hY hX₀ hY₀
  let G₀ := @dmStackDerivedPullback Y (schemeStack T) t.1 hY (SDM T) hY₀ hT₀
  let rM := inducedEtaleRingedToposMorphism r hM hY
  let lamr := derivedPullbackLocIso _ _ rM ΦX ΦY
  have he₀ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₀ hT₀).choose_spec
  have he₁ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₁ hT₁).choose_spec
  rw [he₀, he₁]
  rw [ΦT.equiv.functor.map_comp, Category.assoc]
  have hθ :
      ΦT.equiv.functor.map
          ((@dmEtaleDerivedTwoMorphism X (schemeStack T) hM (SDM T) _ _ t.2.1.symm hX₀ hT₀ ≪≫
            @dmDerivedPullbackCompIso X Y (schemeStack T) r t.1 hM hY (SDM T) hX₀ hY₀ hT₀).hom.app L) ≫
        lamt.hom.app (R₀.obj L) ≫ G₁.map (lamr.hom.app L) =
      lamg.hom.app L ≫
        (@dmEtaleDerivedTwoMorphism X (schemeStack T) hM (SDM T) _ _ t.2.1.symm hX₀ hT₁ ≪≫
          @dmDerivedPullbackCompIso X Y (schemeStack T) r t.1 hM hY (SDM T) hX₀ hY₁ hT₁).hom.app L := by
    have hg0 := (by letI := hX₀; letI := hT₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) gM)
    have hg1 := (by letI := hX₀; letI := hT₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) gM)
    have hr0 := (by letI := hX₀; letI := hY₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) rM)
    have hr1 := (by letI := hX₀; letI := hY₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) rM)
    have ht0 := (by letI := hY₀; letI := hT₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) tM)
    have ht1 := (by letI := hY₁; letI := hT₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) tM)
    let tgM := inducedEtaleRingedToposMorphism (t.1 ≫ r) hM (SDM T)
    let rtM := rM.comp tM
    have htg0 := (by letI := hX₀; letI := hT₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) tgM)
    have htg1 := (by letI := hX₀; letI := hT₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) tgM)
    have hrt0 := (by letI := hX₀; letI := hT₀; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) rtM)
    have hrt1 := (by letI := hX₀; letI := hT₁; exact Sheaf.ringedToposTotalLeftPullback_coherence.2.1 (R := _) (S := _) rtM)
    letI := hg0.choose; letI := hg0.choose_spec; letI := hg1.choose_spec
    letI := hr0.choose; letI := hr0.choose_spec; letI := hr1.choose_spec
    letI := ht0.choose; letI := ht0.choose_spec; letI := ht1.choose_spec
    letI := htg0.choose; letI := htg0.choose_spec; letI := htg1.choose_spec
    letI := hrt0.choose; letI := hrt0.choose_spec; letI := hrt1.choose_spec
    dsimp only [dmEtaleDerivedTwoMorphism, dmDerivedPullbackCompIso, Iso.trans_hom,
      NatTrans.comp_app, lamt, lamr, lamg, tgM, G₁, R₀, dmStackDerivedPullback]
    simp only [ΦT.equiv.functor.map_comp, Category.assoc]
    rw [derivedPullbackLocIso_comp _ _ _ rM tM ΦX ΦY ΦT L,
      ← Category.assoc _ ((derivedPullbackLocIso _ _ rtM ΦX ΦT).hom.app L),
      derivedPullbackLocIso_twoIso _ _
        (etaleRingedToposCompositionIso (X := X) (Y := Y) (Z := schemeStack T) r t.1 hM hY (SDM T))
        ΦX ΦT L,
      Category.assoc]
    erw [reassoc_of% (derivedPullbackLocIso_twoIso _ _
        (etaleRingedToposTwoCellIso (X := X) (Y := schemeStack T) hM (SDM T) t.2.1.symm)
        ΦX ΦT L)]
    rfl
  have hbc_pi :
      ΦY.equiv.functor.map
          ((@RelativeDmCotangentDescent X B Y (schemeStack T') hM hY hB (SDM T').isAlgebraicStack
              p q r h' (twoFibreProductComm.{0, 1} p h') I C hX₀ hY₀).val ≫
            (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₀).inv) ≫
        ΦY.eQ.hom.app Cq =
      lamr.hom.app L ≫
        (@RelativeDmCotangentDescent X B Y (schemeStack T') hM hY hB (SDM T').isAlgebraicStack
            p q r h' (twoFibreProductComm.{0, 1} p h') I C hX₀ hY₁).val ≫
        (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₁).inv := by
    rw [ΦY.equiv.functor.map_comp, Category.assoc]
    have hC := dmCotangentPresentationIso_loc_comm hY (SDM T') q C ΦY
    have hC_inv :
        ΦY.equiv.functor.map (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₀).inv ≫
          ΦY.eQ.hom.app Cq =
        (dmCotangentObjLocIso hY (SDM T').isAlgebraicStack C ΦY).hom ≫
          (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₁).inv := by
      have h := congrArg (fun u => ΦY.equiv.functor.map
        (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₀).inv ≫
        u ≫ (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₁).inv) hC
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
        ← ΦY.equiv.functor.map_comp_assoc, Iso.inv_hom_id, ΦY.equiv.functor.map_id,
        Category.id_comp] at h
      exact h.symm
    rw [hC_inv]
    have hDesc := relativeDmCotangentDescent_loc_comm hM hY hB (SDM T').isAlgebraicStack
      p q r h' (twoFibreProductComm.{0, 1} p h') I C ΦX ΦY
    have hρI := dmCotangentObjLocIso_refl hM hB I hX₀
    dsimp only at hDesc
    rw [hρI, CategoryTheory.Functor.map_id] at hDesc
    erw [Category.id_comp] at hDesc
    rw [reassoc_of% hDesc]
  have hnatLamt := lamt.hom.naturality
    ((@RelativeDmCotangentDescent X B Y (schemeStack T') hM hY hB (SDM T').isAlgebraicStack
        p q r h' (twoFibreProductComm.{0, 1} p h') I C hX₀ hY₀).val ≫
      (@dmCotangentPresentationIso Y (schemeStack T') hY (SDM T') q C hY₀).inv)
  dsimp only [Functor.comp_map] at hnatLamt
  dsimp only [tM, rM, t, r, q, Y, L, R₀, G₀, G₁, hY, dmStackDerivedPullback] at hnatLamt hbc_pi hθ ⊢
  rw [reassoc_of% hnatLamt, ← Functor.map_comp, hbc_pi]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hθ]

/-- Compatibility of the pulled-back obstruction class across two derived-category localizations. -/
private theorem bfLiftChangeLocalization_obstruction
    {X B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B)
    (hM : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    {hX₀ : HasDerivedCategory.{1} (Modules X)}
    (E : @DerivedCategory _ _ _ hX₀)
    (φ : E ⟶ @RelativeDmCotangentPresentation.cotangentObject X B p hM hB I hX₀)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
    (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    {hY₀ hY₁ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))}
    {hT₀ hT₁ : HasDerivedCategory.{1} (Modules (schemeStack T))}
    (ΦY : DerivedLocComparison hY₀ hY₁) (ΦT : DerivedLocComparison hT₀ hT₁) :
    let F₀ := @dmStackDerivedPullback X (schemeStack T) g hM (SDM T) hX₀ hT₀
    let F₁ := @dmStackDerivedPullback X (schemeStack T) g hM (SDM T) hX₀ hT₁
    let e₀ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₀ hT₀).choose
    let e₁ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₁ hT₁).choose
    let gM := inducedEtaleRingedToposMorphism g hM (SDM T)
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    let ΦX : DerivedLocComparison hX₀ hX₀ := DerivedLocComparison.refl hX₀
    let lamg := derivedPullbackLocIso _ _ gM ΦX ΦT
    lamg.hom.app E ≫ ((F₁.map φ ≫ e₁.hom) ≫
        @squareZeroBaseChangedObstruction X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ I C Bpres hY₁ hT₁) =
      ΦT.equiv.functor.map ((F₀.map φ ≫ e₀.hom) ≫
        @squareZeroBaseChangedObstruction X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ I C Bpres hY₀ hT₀) ≫
      (ΦT.singleZeroShiftOneIso CoeffJ).hom := by
  intro F₀ F₁ e₀ e₁ gM iM CoeffJ ΦX lamg
  let Y := twoFibreProductStack p h'
  let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
  let hY := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1
  let t := squareZeroBaseChangedPoint i p g h' γ
  let K₀ := @squareZeroBaseChangedCotangent X B hM.isAlgebraicStack hB T T' i p hp g h' γ I C hY₀ hT₀
  let fId := Pseudofunctor.StrongTrans.id (schemeStack T').toSchPseudofunctor
  let cell := t.2.2 ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap i)).symm
  dsimp only [squareZeroBaseChangedObstruction]
  have hnatφ := lamg.hom.naturality φ
  dsimp only [Functor.comp_map, ΦX, DerivedLocComparison.refl, CategoryTheory.Equivalence.refl,
    Functor.id_map] at hnatφ
  have hBaseL := bfLiftChangeLocalization_baseL (hX₀ := hX₀) p hM hB hp I i g h' γ C ΦY ΦT
  simp only [Category.assoc, ΦT.equiv.functor.map_comp]
  rw [← Category.assoc (lamg.hom.app E)]
  erw [← hnatφ]
  rw [Category.assoc]
  congr 1
  rw [← ΦT.equiv.functor.map_comp_assoc e₀.hom K₀.2]
  erw [reassoc_of% hBaseL]
  congr 1
  erw [← reassoc_of% (dmSquareZeroCotangentMap_loc_comm hY (SDM T') i q t.1 fId cell C Bpres ΦY ΦT)]
  congr 1
  rw [← ΦT.equiv.functor.map_comp_assoc]
  exact (ΦT.cotangentSquareZeroQuotientTruncation_comm iM.structureMap
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).symm

/-- Localization compatibility of `squareZeroBaseChangedDiagonalDifference`. -/
private theorem bfLiftChangeLocalization_diagDifference
    {X B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B)
    (hM : IsAlgebraicStack X) (hB : IsAlgebraicStack B)
    (hp : HasSeparatedUnramifiedDiagonal p)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))
    {hY₀ hY₁ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))}
    {hT₀ hT₁ : HasDerivedCategory.{1} (Modules (schemeStack T))}
    (ΦY : DerivedLocComparison hY₀ hY₁) (ΦT : DerivedLocComparison hT₀ hT₁)
    (u v : isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ))) :
    let Y := twoFibreProductStack p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
    let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
    let hY := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1
    let hD := dmRelativeSelfProduct_isDeligneMumford hY (SDM T') q
    let t := squareZeroBaseChangedPoint i p g h' γ
    let G₁ := @dmStackDerivedPullback Y (schemeStack T) t.1 hY (SDM T) hY₁ hT₁
    let tM := inducedEtaleRingedToposMorphism t.1 hY (SDM T)
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let δM := inducedEtaleRingedToposMorphism (X := D) (X' := Y)
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hD hY
    let Cδ := cotangentCochainComplexOfSheafMap.{1} δM.structureMap
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    let lamt := derivedPullbackLocIso _ _ tM ΦY ΦT
    ΦT.equiv.functor.map
        (@squareZeroBaseChangedDiagonalDifference X B hM hB T T' _ i hi p hp g h' γ
          hD AΔ Bpres hY₀ hT₀ u v) ≫
      (ΦT.singleZeroShiftOneIso CoeffJ).hom =
    lamt.hom.app (@dmEtaleCotangentComplex Y D (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hY hD hY₀) ≫
      G₁.map (ΦY.eQ.hom.app Cδ) ≫
      (@squareZeroBaseChangedDiagonalDifference X B hM hB T T' _ i hi p hp g h' γ
        hD AΔ Bpres hY₁ hT₁ u v) := by
  intro Y q D hY hD t G₁ tM iM δM Cδ CoeffJ lamt
  refine Quotient.inductionOn₂ u v ?_
  intro a b
  change ΦT.equiv.functor.map
      (letI := hY₀; letI := hT₀
       squareZeroBaseChangedPairObstruction hM hB i hi p hp g h' γ
        hD AΔ Bpres b a) ≫
      (ΦT.singleZeroShiftOneIso CoeffJ).hom =
    lamt.hom.app _ ≫ G₁.map (ΦY.eQ.hom.app Cδ) ≫
      (letI := hY₁; letI := hT₁
       squareZeroBaseChangedPairObstruction hM hB i hi p hp g h' γ
        hD AΔ Bpres b a)
  dsimp only [squareZeroBaseChangedPairObstruction]
  let H := squareZeroBaseChangedLiftPairSquare_exists i p g h' γ b a
  rw [ΦT.equiv.functor.map_comp, Category.assoc]
  have hTr := ΦT.cotangentSquareZeroQuotientTruncation_comm iM.structureMap
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2
  dsimp only at hTr
  erw [hTr]
  have hSq := dmSquareZeroCotangentMap_loc_comm hY hD i
    (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q)
    t.1 H.choose H.choose_spec.choose AΔ Bpres ΦY ΦT
  dsimp only at hSq
  erw [reassoc_of% hSq]
  first | done | rfl

/-- On one pair of derived categories, `homologyToSingleAddEquiv` sends
`squareZeroBaseChangedDifference` to the degree-0 homology of `K.2`, the test diagonal
homology isomorphism, and the shifted diagonal difference. -/
private theorem bfLiftChangeLocalization_homology_diff
    {X B : StackInGroupoids.{0}} (hM : IsAlgebraicStack X) (hB : IsAlgebraicStack B)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (I : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
    (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))
    [hY₀ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))]
    [hT₀ : HasDerivedCategory.{1} (Modules (schemeStack T))]
    {Z : DerivedCategory (Modules (schemeStack T))}
    (hZ : DerivedCategory.IsLE Z 0)
    (u : Z ⟶ (squareZeroBaseChangedCotangent hM hB i p hp g h' γ I C).1)
    (y x : isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ)))
    (hΔ : DerivedCategory.IsLE
      ((dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
          (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1 (SDM T)).obj
        (dmEtaleCotangentComplex (relativeStackDiagonal.{0, 1} (C := Scheme.{0})
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
          (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1
          (dmRelativeSelfProduct_isDeligneMumford
            (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1 (SDM T')
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))) (-1)) :
    let Y := twoFibreProductStack p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1
    let hq := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').2
    let hD := dmRelativeSelfProduct_isDeligneMumford hY (SDM T') q
    let t := squareZeroBaseChangedPoint i p g h' γ
    let K := squareZeroBaseChangedCotangent hM hB i p hp g h' γ I C
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    homologyToSingleAddEquiv Z 0 hZ CoeffJ
        (u ≫ squareZeroBaseChangedDifference hM hB i hi p hp g h' γ hD AΔ Bpres I C y x) =
      (DerivedCategory.homologyFunctor (Modules (schemeStack T)) 0).map (u ≫ K.2) ≫
        (dmEtaleTestDiagonalHomologyIso hY (SDM T') q hq hD t.1).hom ≫
        homologyToSingleAddEquiv _ (-1) hΔ CoeffJ
          (squareZeroBaseChangedDiagonalDifference hM hB i hi p hp g h' γ hD AΔ Bpres y x ≫
            ((DerivedCategory.singleFunctors (Modules (schemeStack T))).shiftIso 1 (-1) 0 (by simp)).hom.app CoeffJ) := by
  intro Y q hY hq hD t K iM CoeffJ
  have hK_le : DerivedCategory.IsLE K.1 0 :=
    (squareZeroBaseChangedCotangent_top hM hB i p hp g h' γ I C).1
  have hsrc : homologyToSingleAddEquiv Z 0 hZ CoeffJ
      (u ≫ squareZeroBaseChangedDifference hM hB i hi p hp g h' γ hD AΔ Bpres I C y x) =
    (DerivedCategory.homologyFunctor (Modules (schemeStack T)) 0).map u ≫
      homologyToSingleAddEquiv K.1 0 hK_le CoeffJ
        (squareZeroBaseChangedDifference hM hB i hi p hp g h' γ hD AΔ Bpres I C y x) := by
    simp only [homologyToSingleAddEquiv, AddEquiv.ofBijective_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Functor.map_comp, Category.assoc]
  rw [hsrc]
  dsimp only [squareZeroBaseChangedDifference, squareZeroBaseChangedDifferenceTransport]
  rw [derivedCotangentDifferenceTransport_def]
  erw [AddEquiv.apply_symm_apply]
  dsimp only [squareZeroBaseChangedDiagonalHomologyIso, Iso.trans_hom, asIso_hom]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc]

/-- Compatibility of the pulled-back lift difference classes across two derived-category
localizations. -/
private theorem bfLiftChangeLocalization_difference
    {X B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B)
    (hM : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    {hX₀ : HasDerivedCategory.{1} (Modules X)}
    (E : @DerivedCategory _ _ _ hX₀)
    (φ : E ⟶ @RelativeDmCotangentPresentation.cotangentObject X B p hM hB I hX₀)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
    (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))
    {hY₀ hY₁ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))}
    {hT₀ hT₁ : HasDerivedCategory.{1} (Modules (schemeStack T))}
    (ΦY : DerivedLocComparison hY₀ hY₁) (ΦT : DerivedLocComparison hT₀ hT₁)
    (y x : isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ))) :
    let Y := twoFibreProductStack p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1
    let hD := dmRelativeSelfProduct_isDeligneMumford hY (SDM T') q
    let F₀ := @dmStackDerivedPullback X (schemeStack T) g hM (SDM T) hX₀ hT₀
    let F₁ := @dmStackDerivedPullback X (schemeStack T) g hM (SDM T) hX₀ hT₁
    let e₀ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₀ hT₀).choose
    let e₁ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₁ hT₁).choose
    let gM := inducedEtaleRingedToposMorphism g hM (SDM T)
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    let ΦX : DerivedLocComparison hX₀ hX₀ := DerivedLocComparison.refl hX₀
    let lamg := derivedPullbackLocIso _ _ gM ΦX ΦT
    lamg.hom.app E ≫ ((F₁.map φ ≫ e₁.hom) ≫
        @squareZeroBaseChangedDifference X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ
          hD AΔ Bpres hY₁ hT₁ I C y x) =
      ΦT.equiv.functor.map ((F₀.map φ ≫ e₀.hom) ≫
        @squareZeroBaseChangedDifference X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ
          hD AΔ Bpres hY₀ hT₀ I C y x) ≫
      (ΦT.singleIso 0 CoeffJ).hom := by
  intro Y q hY hD F₀ F₁ e₀ e₁ gM iM CoeffJ ΦX lamg
  let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
  let hq := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').2
  let t := squareZeroBaseChangedPoint i p g h' γ
  let L := @RelativeDmCotangentPresentation.cotangentObject X B p hM hB I hX₀
  let G₁ := @dmStackDerivedPullback Y (schemeStack T) t.1 hY (SDM T) hY₁ hT₁
  let K₀ := @squareZeroBaseChangedCotangent X B hM.isAlgebraicStack hB T T' i p hp g h' γ I C hY₀ hT₀
  let tM := inducedEtaleRingedToposMorphism t.1 hY (SDM T)
  let δM := inducedEtaleRingedToposMorphism (X := D) (X' := Y)
    (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hD hY
  let Cδ := cotangentCochainComplexOfSheafMap.{1} δM.structureMap
  let lamt := derivedPullbackLocIso _ _ tM ΦY ΦT
  have hBaseL := bfLiftChangeLocalization_baseL (hX₀ := hX₀) p hM hB hp I i g h' γ C ΦY ΦT
  have hnatφ := lamg.hom.naturality φ
  dsimp only [Functor.comp_map, ΦX, DerivedLocComparison.refl, CategoryTheory.Equivalence.refl,
    Functor.id_map] at hnatφ
  simp only [Category.assoc, ΦT.equiv.functor.map_comp]
  rw [← Category.assoc (lamg.hom.app E)]
  erw [← hnatφ]
  rw [Category.assoc]
  congr 1
  have hFL₀_le : @DerivedCategory.IsLE _ _ _ hT₀ (F₀.obj L) 0 := by
    letI := hT₀
    haveI : DerivedCategory.IsLE K₀.1 0 :=
      (@squareZeroBaseChangedCotangent_top X B hM.isAlgebraicStack hB T T' i p hp g h' γ I C hY₀ hT₀).1
    exact DerivedCategory.TStructure.t.isLE_of_iso e₀.symm 0
  have hFL₀1_le : @DerivedCategory.IsLE _ _ _ hT₁ (ΦT.equiv.functor.obj (F₀.obj L)) 0 :=
    (ΦT.homologyIso_props 0).2.1 (F₀.obj L) |>.1 hFL₀_le
  have hΔ₀_le : @DerivedCategory.IsLE _ _ _ hT₀
      ((@dmStackDerivedPullback Y (schemeStack T) t.1 hY (SDM T) hY₀ hT₀).obj
        (@dmEtaleCotangentComplex Y D (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hY hD hY₀)) (-1) := by
    letI := hY₀; letI := hT₀
    exact (derivedPullbackTopHomology_isIso tM
      (dmEtaleCotangentComplex (X := Y) (S := D) (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hY hD)
      (-1) (dmEtaleDiagonalCotangent_isLE hY q hq hD)).choose
  have hΔ₁_le : @DerivedCategory.IsLE _ _ _ hT₁
      ((@dmStackDerivedPullback Y (schemeStack T) t.1 hY (SDM T) hY₁ hT₁).obj
        (@dmEtaleCotangentComplex Y D (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hY hD hY₁)) (-1) := by
    letI := hY₁; letI := hT₁
    exact (derivedPullbackTopHomology_isIso tM
      (dmEtaleCotangentComplex (X := Y) (S := D) (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hY hD)
      (-1) (dmEtaleDiagonalCotangent_isLE hY q hq hD)).choose
  apply (@homologyToSingleAddEquiv _ _ _ hT₁ (ΦT.equiv.functor.obj (F₀.obj L)) 0 hFL₀1_le CoeffJ).injective
  rw [← ΦT.equiv.functor.map_comp_assoc]
  rw [ΦT.homologyToSingleAddEquiv_comm 0 (F₀.obj L) hFL₀_le CoeffJ]
  have hDiff0 := @bfLiftChangeLocalization_homology_diff X B hM.isAlgebraicStack hB T T' _ i hi
    p hp g h' γ I C Bpres AΔ hY₀ hT₀ (F₀.obj L) hFL₀_le e₀.hom y x hΔ₀_le
  have hDiff1 := @bfLiftChangeLocalization_homology_diff X B hM.isAlgebraicStack hB T T' _ i hi
    p hp g h' γ I C Bpres AΔ hY₁ hT₁ (ΦT.equiv.functor.obj (F₀.obj L)) hFL₀1_le
    (lamg.hom.app L ≫ e₁.hom) y x hΔ₁_le
  dsimp only at hDiff0 hDiff1
  simp only [Category.assoc] at hDiff1
  erw [hDiff0, hDiff1]
  have hnatH0 := (ΦT.homologyIso 0).hom.naturality (e₀.hom ≫ K₀.2)
  dsimp only [Functor.comp_map] at hnatH0
  rw [← Category.assoc ((ΦT.homologyIso 0).hom.app _), ← hnatH0, Category.assoc]
  erw [reassoc_of% (dmEtaleTestDiagonalHomologyIso_loc_comm hY (SDM T') q hq hD t.1 ΦY ΦT)]
  rw [← Functor.map_comp_assoc]
  erw [← hBaseL]
  congr 2
  have hDiag := bfLiftChangeLocalization_diagDifference p hM.isAlgebraicStack hB hp i hi g h' γ
    Bpres AΔ ΦY ΦT y x
  dsimp only at hDiag
  erw [← ΦT.homologyToSingleAddEquiv_comm (-1) _ hΔ₀_le CoeffJ]
  rw [ΦT.equiv.functor.map_comp, Category.assoc, ΦT.singleShiftIso_comm CoeffJ,
    ← Category.assoc (ΦT.equiv.functor.map _), hDiag]
  simp only [homologyToSingleAddEquiv, AddEquiv.ofBijective_apply, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  rw [← Functor.map_comp_assoc]
  have hinv : G₁.map (ΦY.eQ.inv.app Cδ) ≫ lamt.inv.app _ ≫ lamt.hom.app _ ≫ G₁.map (ΦY.eQ.hom.app Cδ) = 𝟙 _ := by
    rw [Iso.inv_hom_id_app_assoc, ← G₁.map_comp, Iso.inv_hom_id_app, G₁.map_id]
  simp only [Category.assoc]
  erw [reassoc_of% hinv]
  first | done | rfl

/-- On the base change Y of the source along the thickening, with one derived category of
module sheaves on Y and one on the small etale site of T, torsor subtraction in
`squareZeroBaseChangedLiftTorsor` is `squareZeroBaseChangedDifference`. -/
private theorem squareZeroBaseChangedLiftTorsor_vsub
    {X B : StackInGroupoids.{0}} (hM : IsAlgebraicStack X) (hB : IsAlgebraicStack B)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := B) p)
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
    (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))
    [HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))]
    [HasDerivedCategory.{1} (Modules (schemeStack T))]
    (hne : Nonempty (isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ))))
    (y x : isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ))) :
    @VSub.vsub _ _ (letI := hne;
        (squareZeroBaseChangedLiftTorsor hM hB i hi p hp g h' γ
          (dmRelativeSelfProduct_isDeligneMumford
            (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1 (SDM T')
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
          AΔ Bpres A C).toVSub) y x =
      squareZeroBaseChangedDifference hM hB i hi p hp g h' γ
        (dmRelativeSelfProduct_isDeligneMumford
          (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1 (SDM T')
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
        AΔ Bpres A C y x :=
  rfl

/-- Change the two module localizations in the pullback of a descended cotangent
object. The target comparison is specified on homotopy categories so that the
same equivalence can be used to compare derived internal Homs. -/
def normalCotangentPullbackLocIso
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation (X := X) (S := S) f)
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (O : Sheaf J CommRingCat.{1})
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) O)
    (i j : HasDerivedCategory.{1} (Modules X))
    (k l : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O)))
    (E : @DerivedCategory _ _ _ k ≌ @DerivedCategory _ _ _ l)
    (eQh : (@DerivedCategory.Qh _ _ _ k) ⋙ E.functor ≅ (@DerivedCategory.Qh _ _ _ l)) :
    E.functor.obj
      ((@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ _ O v i k).obj
        (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A i)) ≅
      (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ _ O v j l).obj
        (@RelativeDmCotangentPresentation.cotangentObject X S f hX hS A j) := by
  let Φ := DerivedLocComparison.uniq i j
  let Ψ : DerivedLocComparison k l := ⟨E, eQh⟩
  exact (derivedPullbackLocIso _ O v Φ Ψ).app _ ≪≫
    (@Sheaf.ringedToposTotalLeftPullback _ _ _ _ _ _ _ _ _ _ _ _ _ O v j l).mapIso
      (dmCotangentObjLocIso hX hS A Φ)

end ChangeLocalizationHelpers

/-- The square-zero lift criterion is preserved on replacing the localizations
used to form the two derived categories of the lifting diagram. -/
@[blueprint "bf_lift_change_localization"]
theorem bfLiftChangeLocalization
    {X B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X B)
    (hM : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules X)) (φ : E ⟶ I.cotangentObject hM hB) :
      ∀ (T T' : Scheme.{0}) (i : T ⟶ T') [IsAffine T] [IsAffine T']
        (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let Y := twoFibreProductStack p h'
      let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
      ∀ [HasDerivedCategory.{1} (Modules Y)]
        [HasDerivedCategory.{1} (Modules (schemeStack T))]
        (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
        (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q)),
      (let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hM (SDM T)
       let e := (bfSquareZeroCotangentModel hM hB i p hp g h' γ I C).choose
       bfSquareZeroLiftConditions hM.isAlgebraicStack hB i hi p hp g h' γ I C Bpres AΔ
         (F.map φ ≫ e.hom)) →
      ∀ [HasDerivedCategory.{1} (Modules Y)]
        [HasDerivedCategory.{1} (Modules (schemeStack T))],
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hM (SDM T)
      let e := (bfSquareZeroCotangentModel hM hB i p hp g h' γ I C).choose
      bfSquareZeroLiftConditions hM.isAlgebraicStack hB i hi p hp g h' γ I C Bpres AΔ
        (F.map φ ≫ e.hom) := by
  let hX₀ : HasDerivedCategory.{1} (Modules X) := inferInstance
  intro T T' i _ _ hi g h' γ Y q D hY₀ hT₀ C Bpres AΔ hCond
  intro hY₁ hT₁
  let ΦX : DerivedLocComparison hX₀ hX₀ := DerivedLocComparison.refl hX₀
  let ΦY : DerivedLocComparison hY₀ hY₁ := DerivedLocComparison.uniq hY₀ hY₁
  let ΦT : DerivedLocComparison hT₀ hT₁ := DerivedLocComparison.uniq hT₀ hT₁
  letI : ΦT.equiv.functor.Additive := ΦT.functor_additive
  let F₀ := @dmStackDerivedPullback X (schemeStack T) g hM (SDM T) hX₀ hT₀
  let F₁ := @dmStackDerivedPullback X (schemeStack T) g hM (SDM T) hX₀ hT₁
  let e₀ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₀ hT₀).choose
  let e₁ := (@bfSquareZeroCotangentModel X B hM hB T T' i p hp g h' γ I C hX₀ hY₁ hT₁).choose
  let gM := inducedEtaleRingedToposMorphism g hM (SDM T)
  let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
  let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
  let lamg := derivedPullbackLocIso _ _ gM ΦX ΦT
  have hCond' := (@bfSquareZeroLiftConditions_iff X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ I C Bpres AΔ hY₀ hT₀ _ (F₀.map φ ≫ e₀.hom)).mp hCond
  refine (@bfSquareZeroLiftConditions_iff X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ I C Bpres AΔ hY₁ hT₁ _ (F₁.map φ ≫ e₁.hom)).mpr ?_
  exact bfLiftConditions_transport (D₀ := @DerivedCategory _ _ _ hT₀) (D₁ := @DerivedCategory _ _ _ hT₁)
    ΦT.equiv (F₀.map φ ≫ e₀.hom) _ _ (F₁.map φ ≫ e₁.hom) _ _
    (lamg.app E) (ΦT.singleIso 0 CoeffJ) (ΦT.singleZeroShiftOneIso CoeffJ)
    (bfLiftChangeLocalization_obstruction p hM hB hp I E φ i hi g h' γ C Bpres ΦY ΦT)
    (fun hne y x => by
      rw [@squareZeroBaseChangedLiftTorsor_vsub X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ I C Bpres AΔ hY₀ hT₀ hne y x,
        @squareZeroBaseChangedLiftTorsor_vsub X B hM.isAlgebraicStack hB T T' _ i hi p hp g h' γ I C Bpres AΔ hY₁ hT₁ hne y x]
      exact bfLiftChangeLocalization_difference p hM hB hp I E φ i hi g h' γ C Bpres AΔ ΦY ΦT y x)
    hCond'

end HodgeAtoms.Stack

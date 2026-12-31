module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import Mathlib.CategoryTheory.Adjunction.Mates
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomMapLeftConjugate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.FlatKResolution

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe w

/-- Transpose of the augmentation counit followed by cotangent base change
through the intermediate augmentation adjunction: it is direct image along
the augmentation of the transpose of base change, followed by the conjugate
of the projection square isomorphism. -/
@[blueprint "ringed_topos_cotangent_counit_base_change_transpose"]
theorem ringedToposCotangentCounitBaseChange_transpose
    {C C' Cm E Em : Type w} [SmallCategory C] [SmallCategory C'] [SmallCategory Cm]
    [SmallCategory E] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E} {Mm : GrothendieckTopology Em}
    {R : Sheaf J CommRingCat.{w}} {Bm : Sheaf J' CommRingCat.{w}} {B : Sheaf Jm CommRingCat.{w}}
    {T : Sheaf M CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    (ε : RingedToposMorphism R B) (εm : RingedToposMorphism R Bm)
    [(moduleDirectImage ε).Additive]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π : RingedToposMorphism B Bm) (κ : RingedToposMorphism T Tm)
    (eπ : RingedToposMorphism.Iso (ε.comp π) ((RingedToposMorphism.id R).comp εm))
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm)) :
    (((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
          (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj).homEquiv
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F))
        (ringedToposCotangentComplex.{w} Fm)
        ((ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π eπ).hom.app
            ((unboundedTotalDirectImage ε).obj
              (ringedToposCotangentComplex.{w} F)) ≫
          (ringedToposTotalLeftPullback B Bm π).map
            ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
              (ringedToposCotangentComplex.{w} F)) ≫
          ringedToposCotangentBaseChange.{w} F Fm κ π dπ)) =
      (unboundedTotalDirectImage ε).map
          ((derivedPullbackDirectImageAdjunction B Bm π).derivedAdj.homEquiv
            (ringedToposCotangentComplex.{w} F) (ringedToposCotangentComplex.{w} Fm)
            (ringedToposCotangentBaseChange.{w} F Fm κ π dπ)) ≫
        (conjugateEquiv
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction B Bm π).derivedAdj)
          ((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj)
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
            π eπ).hom).app
          (ringedToposCotangentComplex.{w} Fm) := by
  have hgen : ∀ {C₀ C₁ C₂ : Type (w + 1)} [Category.{w} C₀] [Category.{w} C₁] [Category.{w} C₂]
      {Lε : C₀ ⥤ C₁} {Rε : C₁ ⥤ C₀} {Lπ : C₁ ⥤ C₂} {Rπ : C₂ ⥤ C₁}
      (Aε : Lε ⊣ Rε) (Aπ : Lπ ⊣ Rπ) (W : C₁) (Y : C₂) (BC : Lπ.obj W ⟶ Y),
      (Aε.comp Aπ).homEquiv (Rε.obj W) Y (Lπ.map (Aε.counit.app W) ≫ BC) =
        Rε.map (Aπ.homEquiv W Y BC) := by
    intro C₀ C₁ C₂ _inst₀ _inst₁ _inst₂ Lε Rε Lπ Rπ Aε Aπ W Y BC
    have hnat : Aπ.unit.app (Lε.obj (Rε.obj W)) ≫ Rπ.map (Lπ.map (Aε.counit.app W)) =
        Aε.counit.app W ≫ Aπ.unit.app W :=
      (Aπ.unit.naturality (Aε.counit.app W)).symm
    have htri : Aε.unit.app (Rε.obj W) ≫ Rε.map (Aε.counit.app W) = 𝟙 _ :=
      Aε.right_triangle_components W
    have h2 : Aπ.unit.app (Lε.obj (Rε.obj W)) ≫
          (Rπ.map (Lπ.map (Aε.counit.app W)) ≫ Rπ.map BC) =
        Aε.counit.app W ≫ Aπ.unit.app W ≫ Rπ.map BC := by
      rw [← Category.assoc, hnat, Category.assoc]
    calc (Aε.comp Aπ).homEquiv (Rε.obj W) Y (Lπ.map (Aε.counit.app W) ≫ BC)
        = Aε.unit.app (Rε.obj W) ≫ Rε.map (Aπ.unit.app (Lε.obj (Rε.obj W))) ≫
            Rε.map (Rπ.map (Lπ.map (Aε.counit.app W)) ≫ Rπ.map BC) := by
          rw [Adjunction.homEquiv_apply, Adjunction.comp_unit_app, Functor.comp_map,
            Functor.map_comp, Category.assoc]
      _ = Aε.unit.app (Rε.obj W) ≫
            Rε.map (Aε.counit.app W ≫ Aπ.unit.app W ≫ Rπ.map BC) := by
          rw [← Functor.map_comp, h2]
      _ = Rε.map (Aπ.homEquiv W Y BC) := by
          rw [Functor.map_comp, ← Category.assoc, htri, Category.id_comp,
            Adjunction.homEquiv_apply]
  have hgen' : (((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.comp
          (derivedPullbackDirectImageAdjunction B Bm π).derivedAdj).homEquiv
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F))
        (ringedToposCotangentComplex.{w} Fm)
        ((ringedToposTotalLeftPullback B Bm π).map
            ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
              (ringedToposCotangentComplex.{w} F)) ≫
          ringedToposCotangentBaseChange.{w} F Fm κ π dπ)) =
      (unboundedTotalDirectImage ε).map
        ((derivedPullbackDirectImageAdjunction B Bm π).derivedAdj.homEquiv
          (ringedToposCotangentComplex.{w} F) (ringedToposCotangentComplex.{w} Fm)
          (ringedToposCotangentBaseChange.{w} F Fm κ π dπ)) :=
    hgen _ _ _ _ _
  have hconj := Stacks.CategoryTheory.homEquiv_comp_conjugateEquiv
    ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.comp
      (derivedPullbackDirectImageAdjunction B Bm π).derivedAdj)
    ((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
      (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj)
    (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π eπ).hom
    ((unboundedTotalDirectImage ε).obj
      (ringedToposCotangentComplex.{w} F))
    (ringedToposCotangentComplex.{w} Fm)
    ((ringedToposTotalLeftPullback B Bm π).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ π dπ)
  rw [← hconj, hgen']

/-- The two-projection counit base-change equation follows from equality of
the two transported mates: transposing both sides through the intermediate
augmentation adjunction and cancelling the first square isomorphism. -/
theorem ringedToposCotangentCounitBaseChange_ofMateEq
    {C C' Cm E Em : Type w} [SmallCategory C] [SmallCategory C'] [SmallCategory Cm]
    [SmallCategory E] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E} {Mm : GrothendieckTopology Em}
    {R : Sheaf J CommRingCat.{w}} {Bm : Sheaf J' CommRingCat.{w}} {B : Sheaf Jm CommRingCat.{w}}
    {T : Sheaf M CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    (ε : RingedToposMorphism R B) (εm : RingedToposMorphism R Bm)
    [(moduleDirectImage ε).Additive]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π₁ π₂ : RingedToposMorphism B Bm) (κ₁ κ₂ : RingedToposMorphism T Tm)
    (eπ₁ : RingedToposMorphism.Iso (ε.comp π₁) ((RingedToposMorphism.id R).comp εm))
    (eπ₂ : RingedToposMorphism.Iso (ε.comp π₂) ((RingedToposMorphism.id R).comp εm))
    (dπ₁ : RingedToposMorphism.Iso (F.comp π₁) (κ₁.comp Fm))
    (dπ₂ : RingedToposMorphism.Iso (F.comp π₂) (κ₂.comp Fm))
    (hmate :
      (unboundedTotalDirectImage ε).map
          ((derivedPullbackDirectImageAdjunction B Bm π₁).derivedAdj.homEquiv
            (ringedToposCotangentComplex.{w} F) (ringedToposCotangentComplex.{w} Fm)
            (ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁)) ≫
        (conjugateEquiv
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction B Bm π₁).derivedAdj)
          ((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj)
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
            π₁ eπ₁).hom).app
          (ringedToposCotangentComplex.{w} Fm) =
      (unboundedTotalDirectImage ε).map
          ((derivedPullbackDirectImageAdjunction B Bm π₂).derivedAdj.homEquiv
            (ringedToposCotangentComplex.{w} F) (ringedToposCotangentComplex.{w} Fm)
            (ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂)) ≫
        (conjugateEquiv
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction B Bm π₂).derivedAdj)
          ((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
            (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj)
          (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
            π₂ eπ₂).hom).app
          (ringedToposCotangentComplex.{w} Fm)) :
    (ringedToposTotalLeftPullback B Bm π₁).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁ =
    ((ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
        π₁ eπ₁).symm ≪≫
        ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
          π₂ eπ₂).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposTotalLeftPullback B Bm π₂).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂ := by
  have h₁ := ringedToposCotangentCounitBaseChange_transpose ε εm F Fm π₁ κ₁ eπ₁ dπ₁
  have h₂ := ringedToposCotangentCounitBaseChange_transpose ε εm F Fm π₂ κ₂ eπ₂ dπ₂
  have heq : ((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
        (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj).homEquiv
      ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F))
      (ringedToposCotangentComplex.{w} Fm)
      ((ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₁ eπ₁).hom.app
          ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) ≫
        (ringedToposTotalLeftPullback B Bm π₁).map
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
            (ringedToposCotangentComplex.{w} F)) ≫
        ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁) =
    ((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
        (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj).homEquiv
      ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F))
      (ringedToposCotangentComplex.{w} Fm)
      ((ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₂ eπ₂).hom.app
          ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) ≫
        (ringedToposTotalLeftPullback B Bm π₂).map
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
            (ringedToposCotangentComplex.{w} F)) ≫
        ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂) := by
    rw [h₁, h₂]; exact hmate
  have hsq := (((derivedPullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).derivedAdj.comp
      (derivedPullbackDirectImageAdjunction R Bm εm).derivedAdj).homEquiv
    ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F))
    (ringedToposCotangentComplex.{w} Fm)).injective heq
  have hτ : ((ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
        π₁ eπ₁).symm ≪≫
        ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
          π₂ eπ₂).hom.app
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) =
      (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₁ eπ₁).inv.app
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π₂ eπ₂).hom.app
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F)) := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [hτ, Category.assoc, ← hsq, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Cotangent base change is the cochain comparison followed by the localized
simplicial cotangent comparison. -/
theorem ringedToposCotangentBaseChange_eq_pullbackCochainComparison_comp
    {C₁ C₂ D₁ D₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory D₁] [SmallCategory D₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    {B : Sheaf J₁ CommRingCat.{w}} {Bm : Sheaf J₂ CommRingCat.{w}}
    {T : Sheaf K₁ CommRingCat.{w}} {Tm : Sheaf K₂ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π : RingedToposMorphism B Bm) (κ : RingedToposMorphism T Tm)
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm)) :
    letI : (modulePullback B Bm π).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
    (ringedToposPullbackCochainComparison B Bm π).app
        (cotangentCochainComplexOfSheafMap.{w} F.structureMap) ≫
      DerivedCategory.Q.map
        (let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2).choose
         let lπ : cotangentSimplicialModuleOfSheafMap.{w} F.structureMap ⋙
             modulePullback B Bm π ⟶
             cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap :=
           ((modulePullbackDirectImageAdjunction B Bm π).whiskerRight _).homEquiv _ _ |>.symm kπ
         (HomologicalComplex.mapExtendCanonicalIso (modulePullback B Bm π)
            ((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap))
            ComplexShape.embeddingDownNat).hom ≫
          (ComplexShape.embeddingDownNat.extendFunctor _).map
            ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
                (modulePullback B Bm π)).hom.app
              (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap) ≫
              (AlgebraicTopology.alternatingFaceMapComplex _).map lπ)) =
      ringedToposCotangentBaseChange.{w} F Fm κ π dπ := by
  letI : (modulePullback B Bm π).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
  have hfact : ((modulePullback B Bm π).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).hom.app
      (cotangentCochainComplexOfSheafMap.{w} F.structureMap) = 𝟙 _ := rfl
  have hmap := ringedToposCotangentMap_def F.structureMap Fm.structureMap π
    (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
    (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2
  have hQhid : (DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf Bm))).map
      (𝟙 (((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf B))
          (ComplexShape.up ℤ) ⋙ (modulePullback B Bm π).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap.{w} F.structureMap)))) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [ringedToposCotangentBaseChange_def, hmap,
    ringedToposPullbackCochainComparison_app, hfact, hQhid]
  simp only [Category.assoc]
  erw [Category.id_comp, Category.assoc]
  rfl

/-- Cotangent base change in the left-transpose form for a flat resolution
and a K-injective replacement. -/
theorem ringedToposCotangentBaseChange_eq_leftOf
    {C₁ C₂ D₁ D₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory D₁] [SmallCategory D₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    {B : Sheaf J₁ CommRingCat.{w}} {Bm : Sheaf J₂ CommRingCat.{w}}
    {T : Sheaf K₁ CommRingCat.{w}} {Tm : Sheaf K₂ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π : RingedToposMorphism B Bm) (κ : RingedToposMorphism T Tm)
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm))
    (res : FlatKResolution.{w} (J := J₁) B
      (cotangentCochainComplexOfSheafMap.{w} F.structureMap))
    (I : CochainComplex (SheafOfModules.{w} (ringCatSheaf Bm)) ℤ)
    (repl : cotangentCochainComplexOfSheafMap.{w} Fm.structureMap ⟶ I)
    (hq : QuasiIso repl) :
    letI : QuasiIso res.toK := res.quasi_iso
    letI : QuasiIso repl := hq
    letI : (modulePullback B Bm π).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
    ringedToposCotangentBaseChange.{w} F Fm κ π dπ =
      (ringedToposTotalLeftPullback B Bm π).map (inv (DerivedCategory.Q.map res.toK)) ≫
        (ringedToposPullbackCochainComparison B Bm π).app res.P ≫
        DerivedCategory.Q.map
          (((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).map res.toK ≫
            (let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
              (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
              (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2).choose
             let lπ : cotangentSimplicialModuleOfSheafMap.{w} F.structureMap ⋙
                 modulePullback B Bm π ⟶
                 cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap :=
               ((modulePullbackDirectImageAdjunction B Bm π).whiskerRight _).homEquiv _ _
                 |>.symm kπ
             (HomologicalComplex.mapExtendCanonicalIso (modulePullback B Bm π)
                ((AlgebraicTopology.alternatingFaceMapComplex _).obj
                  (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap))
                ComplexShape.embeddingDownNat).hom ≫
              (ComplexShape.embeddingDownNat.extendFunctor _).map
                ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
                    (modulePullback B Bm π)).hom.app
                  (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap) ≫
                  (AlgebraicTopology.alternatingFaceMapComplex _).map lπ)) ≫
            repl) ≫
        inv (DerivedCategory.Q.map repl) := by
  letI : QuasiIso res.toK := res.quasi_iso
  letI : QuasiIso repl := hq
  letI : (modulePullback B Bm π).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
  have hα := ringedToposCotangentBaseChange_eq_pullbackCochainComparison_comp F Fm π κ dπ
  have hnat := (ringedToposPullbackCochainComparison B Bm π).naturality res.toK
  simp only [Functor.comp_map] at hnat
  have hαK : (ringedToposPullbackCochainComparison B Bm π).app
        (cotangentCochainComplexOfSheafMap.{w} F.structureMap) =
      (ringedToposTotalLeftPullback B Bm π).map (inv (DerivedCategory.Q.map res.toK)) ≫
        (ringedToposPullbackCochainComparison B Bm π).app res.P ≫
        DerivedCategory.Q.map
          (((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).map res.toK) := by
    rw [← hnat, ← Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hQc : DerivedCategory.Q.map
        (((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).map res.toK ≫
          (let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
            (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
            (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2).choose
           let lπ : cotangentSimplicialModuleOfSheafMap.{w} F.structureMap ⋙
               modulePullback B Bm π ⟶
               cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap :=
             ((modulePullbackDirectImageAdjunction B Bm π).whiskerRight _).homEquiv _ _
               |>.symm kπ
           (HomologicalComplex.mapExtendCanonicalIso (modulePullback B Bm π)
              ((AlgebraicTopology.alternatingFaceMapComplex _).obj
                (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap))
              ComplexShape.embeddingDownNat).hom ≫
            (ComplexShape.embeddingDownNat.extendFunctor _).map
              ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
                  (modulePullback B Bm π)).hom.app
                (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap) ≫
                (AlgebraicTopology.alternatingFaceMapComplex _).map lπ)) ≫
          repl) ≫
      inv (DerivedCategory.Q.map repl) =
    DerivedCategory.Q.map
        (((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).map res.toK) ≫
      DerivedCategory.Q.map
        (let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2).choose
         let lπ : cotangentSimplicialModuleOfSheafMap.{w} F.structureMap ⋙
             modulePullback B Bm π ⟶
             cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap :=
           ((modulePullbackDirectImageAdjunction B Bm π).whiskerRight _).homEquiv _ _
             |>.symm kπ
         (HomologicalComplex.mapExtendCanonicalIso (modulePullback B Bm π)
            ((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap))
            ComplexShape.embeddingDownNat).hom ≫
          (ComplexShape.embeddingDownNat.extendFunctor _).map
            ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
                (modulePullback B Bm π)).hom.app
              (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap) ≫
              (AlgebraicTopology.alternatingFaceMapComplex _).map lπ)) := by
    have hgen : ∀ (nπ : ((modulePullback B Bm π).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (cotangentCochainComplexOfSheafMap.{w} F.structureMap) ⟶
          cotangentCochainComplexOfSheafMap.{w} Fm.structureMap),
        DerivedCategory.Q.map
            (((modulePullback B Bm π).mapHomologicalComplex
                (ComplexShape.up ℤ)).map res.toK ≫ nπ ≫ repl) ≫
          inv (DerivedCategory.Q.map repl) =
        DerivedCategory.Q.map
            (((modulePullback B Bm π).mapHomologicalComplex
                (ComplexShape.up ℤ)).map res.toK) ≫
          DerivedCategory.Q.map nπ := by
      intro nπ
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact hgen _
  rw [← hα, hαK, hQc, Category.assoc, Category.assoc]
  rfl

/-- The transpose of a cotangent base-change map is computed, on flat
resolutions and K-injective replacements, by the ordinary module adjunction
applied degreewise to the cotangent comparison times the given resolution
and replacement maps. -/
theorem homEquiv_cotangentBaseChange_mate
    {C₁ C₂ D₁ D₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory D₁] [SmallCategory D₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂}
    {B : Sheaf J₁ CommRingCat.{w}} {Bm : Sheaf J₂ CommRingCat.{w}}
    {T : Sheaf K₁ CommRingCat.{w}} {Tm : Sheaf K₂ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π : RingedToposMorphism B Bm) (κ : RingedToposMorphism T Tm)
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm))
    (res : FlatKResolution.{w} (J := J₁) B
      (cotangentCochainComplexOfSheafMap.{w} F.structureMap))
    (I : CochainComplex (SheafOfModules.{w} (ringCatSheaf Bm)) ℤ)
    (repl : cotangentCochainComplexOfSheafMap.{w} Fm.structureMap ⟶ I)
    (hq : QuasiIso repl) (hk : I.IsKInjective) :
    letI : QuasiIso res.toK := res.quasi_iso
    letI : QuasiIso repl := hq
    letI : (modulePullback B Bm π).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
    letI : (((moduleDirectImage π).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B))).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf Bm))
        (ComplexShape.up ℤ))) :=
      (hasRightDerived_of_kInjectiveReplacement π
        (fun X => unbounded_k_injective_replacement C₂ J₂ (ringCatSheaf Bm) X)).choose_spec
    ∃ (αc : ((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).obj res.P ⟶ I)
      (β : res.P ⟶ ((moduleDirectImage π).mapHomologicalComplex (ComplexShape.up ℤ)).obj I),
      (∀ n, β.f n = (modulePullbackDirectImageAdjunction B Bm π).homEquiv
        (res.P.X n) (I.X n) (αc.f n)) ∧
      αc = ((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).map res.toK ≫
        (let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2).choose
         let lπ : cotangentSimplicialModuleOfSheafMap.{w} F.structureMap ⋙
             modulePullback B Bm π ⟶
             cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap :=
           ((modulePullbackDirectImageAdjunction B Bm π).whiskerRight _).homEquiv _ _ |>.symm kπ
         (HomologicalComplex.mapExtendCanonicalIso (modulePullback B Bm π)
            ((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap))
            ComplexShape.embeddingDownNat).hom ≫
          (ComplexShape.embeddingDownNat.extendFunctor _).map
            ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
                (modulePullback B Bm π)).hom.app
              (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap) ≫
              (AlgebraicTopology.alternatingFaceMapComplex _).map lπ)) ≫
        repl ∧
      (derivedPullbackDirectImageAdjunction B Bm π).derivedAdj.homEquiv
          (ringedToposCotangentComplex.{w} F) (ringedToposCotangentComplex.{w} Fm)
          (ringedToposCotangentBaseChange.{w} F Fm κ π dπ) =
        inv (DerivedCategory.Q.map res.toK) ≫
          DerivedCategory.Q.map β ≫
          (((moduleDirectImage π).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B))).totalRightDerivedUnit
            (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf Bm)))
            (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf Bm))
              (ComplexShape.up ℤ))).app I ≫
          (unboundedTotalDirectImage π).map (inv (DerivedCategory.Q.map repl)) := by
  letI : QuasiIso res.toK := res.quasi_iso
  letI : QuasiIso repl := hq
  letI : I.IsKInjective := hk
  letI : (modulePullback B Bm π).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
  set αc : ((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).obj res.P ⟶ I :=
    ((modulePullback B Bm π).mapHomologicalComplex (ComplexShape.up ℤ)).map res.toK ≫
      (let kπ := (ringedToposCotangentSimplicialMap_exists F.structureMap Fm.structureMap π
        (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1
        (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).2).choose
       let lπ : cotangentSimplicialModuleOfSheafMap.{w} F.structureMap ⋙
           modulePullback B Bm π ⟶
           cotangentSimplicialModuleOfSheafMap.{w} Fm.structureMap :=
         ((modulePullbackDirectImageAdjunction B Bm π).whiskerRight _).homEquiv _ _ |>.symm kπ
       (HomologicalComplex.mapExtendCanonicalIso (modulePullback B Bm π)
          ((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap))
          ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map
          ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
              (modulePullback B Bm π)).hom.app
            (cotangentSimplicialModuleOfSheafMap.{w} F.structureMap) ≫
            (AlgebraicTopology.alternatingFaceMapComplex _).map lπ)) ≫
      repl with hαcdef
  have hBC := ringedToposCotangentBaseChange_eq_leftOf F Fm π κ dπ res I repl hq
  have hPred := (derivedPullbackDirectImageAdjunction B Bm π).derivedFromOrdinary
  have h₃ := hPred.2.2.1 _ _ res I repl hq hk
  obtain ⟨β, hβf, hβeq⟩ := h₃.1 αc
  refine ⟨αc, β, ?_, ?_, ?_⟩
  · intro n
    rw [hβf n]
  · rfl
  · rw [hBC]
    exact hβeq

/-- The two-projection counit base-change equation follows from equality of
the two composites obtained by precomposing it with the projection square
isomorphism: transposing both sides through the intermediate augmentation
adjunction (the transpose lemma) turns that equality into the mate equality,
and the mate reduction finishes. -/
theorem ringedToposCotangentCounitBaseChange_ofPsiEq
    {C C' Cm E Em : Type w} [SmallCategory C] [SmallCategory C'] [SmallCategory Cm]
    [SmallCategory E] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E} {Mm : GrothendieckTopology Em}
    {R : Sheaf J CommRingCat.{w}} {Bm : Sheaf J' CommRingCat.{w}} {B : Sheaf Jm CommRingCat.{w}}
    {T : Sheaf M CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    (ε : RingedToposMorphism R B) (εm : RingedToposMorphism R Bm)
    [(moduleDirectImage ε).Additive]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π₁ π₂ : RingedToposMorphism B Bm) (κ₁ κ₂ : RingedToposMorphism T Tm)
    (eπ₁ : RingedToposMorphism.Iso (ε.comp π₁) ((RingedToposMorphism.id R).comp εm))
    (eπ₂ : RingedToposMorphism.Iso (ε.comp π₂) ((RingedToposMorphism.id R).comp εm))
    (dπ₁ : RingedToposMorphism.Iso (F.comp π₁) (κ₁.comp Fm))
    (dπ₂ : RingedToposMorphism.Iso (F.comp π₂) (κ₂.comp Fm))
    (hψ :
      (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
          π₁ eπ₁).hom.app
          ((unboundedTotalDirectImage ε).obj
            (ringedToposCotangentComplex.{w} F)) ≫
        (ringedToposTotalLeftPullback B Bm π₁).map
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
            (ringedToposCotangentComplex.{w} F)) ≫
        ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁ =
      (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
          π₂ eπ₂).hom.app
          ((unboundedTotalDirectImage ε).obj
            (ringedToposCotangentComplex.{w} F)) ≫
        (ringedToposTotalLeftPullback B Bm π₂).map
          ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
            (ringedToposCotangentComplex.{w} F)) ≫
        ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂) :
    (ringedToposTotalLeftPullback B Bm π₁).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁ =
    ((ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
        π₁ eπ₁).symm ≪≫
        ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
          π₂ eπ₂).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposTotalLeftPullback B Bm π₂).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂ := by
  apply ringedToposCotangentCounitBaseChange_ofMateEq ε εm F Fm π₁ π₂ κ₁ κ₂
    eπ₁ eπ₂ dπ₁ dπ₂
  have h₁ := ringedToposCotangentCounitBaseChange_transpose ε εm F Fm π₁ κ₁ eπ₁ dπ₁
  have h₂ := ringedToposCotangentCounitBaseChange_transpose ε εm F Fm π₂ κ₂ eπ₂ dπ₂
  rw [← h₁, ← h₂, hψ]

end HodgeAtoms.Stack

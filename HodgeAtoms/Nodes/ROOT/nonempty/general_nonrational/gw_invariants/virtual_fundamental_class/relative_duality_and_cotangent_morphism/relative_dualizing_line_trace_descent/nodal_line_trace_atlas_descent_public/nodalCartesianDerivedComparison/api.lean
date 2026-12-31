module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
universe u v u₁ v₁
attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Square[" Y ";" k "," p ";" f "," a "]" => @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
theorem nodalCartesianDerivedComparison_def {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S} {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X} {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a]) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) (A : DerivedCategory.{u+1} (Mod[X])) :
    nodalCartesianDerivedComparison sq hX hS hY hT A = (dmDerivedBaseChangeComparisonOfCell f a k p (cartesianSquareCell sq) hX hS hY hT (dmDerivedPullbackCompIso a p hS hT hY) (dmDerivedPullbackCompIso f k hS hX hY)).app A := by rfl
/-- Identity coherence for the nodal cartesian derived comparison: on the identity
square with the unitor cell, the comparison agrees with the canonical identity
pullback comparisons. -/
theorem nodalCartesianDerivedComparison_identity {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (sq : Square[X.toSchPseudofunctor;
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor, f;
      f, Pseudofunctor.StrongTrans.id S.toSchPseudofunctor])
    (hcell : cartesianSquareCell sq =
      Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm)
    (C : DerivedCategory.{u+1} (Mod[X])) :
    nodalCartesianDerivedComparison sq hX hS hX hS C ≫
        (R(E[f,hS,hX])).map ((HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX).hom.app C) =
      (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS).hom.app ((R(E[f,hS,hX])).obj C) := by
  classical
  let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
  obtain ⟨-, -, hvert, -⟩ := dmEtaleDerivedPullbackCoherence.choose_spec.choose_spec
  have hrefl : ∀ {Y Z : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
      (hZ : IsDeligneMumford Z) (t : StackInGroupoids.Hom Z Y),
      dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
        (Pseudofunctor.StrongTrans.homCategory
          (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t) = Iso.refl _ := by
    intro Y Z hY hZ t
    have hh := hvert hY hZ (@Iso.refl _
      (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)
      (@Iso.refl _
        (Pseudofunctor.StrongTrans.homCategory
          (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)
    simp only [Iso.trans_refl] at hh
    calc dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
          (Pseudofunctor.StrongTrans.homCategory
            (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)
        = Iso.refl _ ≪≫ dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
            (Pseudofunctor.StrongTrans.homCategory
              (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t) :=
          (Iso.refl_trans _).symm
      _ = ((dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)).symm ≪≫
            dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)) ≪≫
            dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t) := by
          rw [Iso.symm_self_id]
      _ = (dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)).symm ≪≫
            (dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t) ≪≫
              dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
                (Pseudofunctor.StrongTrans.homCategory
                  (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)) := by
          rw [Iso.trans_assoc]
      _ = (dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t)).symm ≪≫
            dmEtaleDerivedTwoMorphism hY hZ (@Iso.refl _
              (Pseudofunctor.StrongTrans.homCategory
                (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t) :=
          congrArg _ hh.symm
      _ = Iso.refl _ := Iso.symm_self_id _
  have hsymm : ∀ {Y Z : StackInGroupoids.{u}} {t t' : StackInGroupoids.Hom Z Y}
      (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (b : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) t t'),
      dmEtaleDerivedTwoMorphism hY hZ b.symm =
        (dmEtaleDerivedTwoMorphism hY hZ b).symm := by
    intro Y Z t t' hY hZ b
    have hh := hvert hY hZ b b.symm
    rw [Iso.self_symm_id, hrefl] at hh
    calc dmEtaleDerivedTwoMorphism hY hZ b.symm
        = Iso.refl _ ≪≫ dmEtaleDerivedTwoMorphism hY hZ b.symm := (Iso.refl_trans _).symm
      _ = ((dmEtaleDerivedTwoMorphism hY hZ b).symm ≪≫
            dmEtaleDerivedTwoMorphism hY hZ b) ≪≫
            dmEtaleDerivedTwoMorphism hY hZ b.symm := by rw [Iso.symm_self_id]
      _ = (dmEtaleDerivedTwoMorphism hY hZ b).symm ≪≫
            (dmEtaleDerivedTwoMorphism hY hZ b ≪≫
              dmEtaleDerivedTwoMorphism hY hZ b.symm) := by rw [Iso.trans_assoc]
      _ = (dmEtaleDerivedTwoMorphism hY hZ b).symm ≪≫ Iso.refl _ := by rw [← hh]
      _ = (dmEtaleDerivedTwoMorphism hY hZ b).symm := Iso.trans_refl _
  have htm : dmEtaleDerivedTwoMorphism hS hX (cartesianSquareCell sq) =
      (dmDerivedPullbackCompIso f idX hS hX hX ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX) ≪≫
        Functor.rightUnitor _) ≪≫
      (dmDerivedPullbackCompIso idS f hS hS hX ≪≫
        Functor.isoWhiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS)
          (dmStackDerivedPullback f hS hX) ≪≫
        Functor.leftUnitor _).symm := by
    rw [hcell, hvert hS hX (Pseudofunctor.StrongTrans.leftUnitor f)
      (Pseudofunctor.StrongTrans.rightUnitor f).symm,
      hsymm hS hX (Pseudofunctor.StrongTrans.rightUnitor f),
      show Pseudofunctor.StrongTrans.leftUnitor f =
        Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f from rfl,
      show Pseudofunctor.StrongTrans.rightUnitor f =
        Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f from rfl,
      dmEtaleDerivedPullbackLeftUnit hS hX f,
      dmEtaleDerivedPullbackRightUnit hS hX f]
    rfl
  have hθ : (dmDerivedPullbackCompIso idS f hS hS hX).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hX (cartesianSquareCell sq)).symm ≪≫
        dmDerivedPullbackCompIso f idX hS hX hX =
      Functor.isoWhiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS)
          (dmStackDerivedPullback f hS hX) ≪≫
        Functor.leftUnitor _ ≪≫ (Functor.rightUnitor (dmStackDerivedPullback f hS hX)).symm ≪≫
        (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX)).symm := by
    rw [htm]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id, Iso.symm_self_id_assoc,
      Iso.self_symm_id, Iso.trans_refl, Iso.refl_trans]
  rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq, hθ]
  have hθhom : (Functor.isoWhiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS)
          (dmStackDerivedPullback f hS hX) ≪≫
        Functor.leftUnitor _ ≪≫
        (Functor.rightUnitor (dmStackDerivedPullback f hS hX)).symm ≪≫
        (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX)).symm).hom =
      Functor.whiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS).hom
          (dmStackDerivedPullback f hS hX) ≫
        ((Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv) ≫
        Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX).inv := by
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
      Functor.isoWhiskerLeft_inv, Category.assoc]
  have hmateapp : (mateEquiv (derivedPullbackDirectImageAdjunction _ _
        E[f,hS,hX]).derivedAdj (derivedPullbackDirectImageAdjunction _ _
        E[f,hS,hX]).derivedAdj
      (Functor.isoWhiskerRight (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS)
          (dmStackDerivedPullback f hS hX) ≪≫
        Functor.leftUnitor _ ≪≫
        (Functor.rightUnitor (dmStackDerivedPullback f hS hX)).symm ≪≫
        (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX)).symm).hom).app C =
      (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso S hS).hom.app ((R(E[f,hS,hX])).obj C) ≫
        (mateEquiv (derivedPullbackDirectImageAdjunction _ _
          E[f,hS,hX]).derivedAdj (derivedPullbackDirectImageAdjunction _ _
          E[f,hS,hX]).derivedAdj
        ((Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv)).app C ≫
        (R(E[f,hS,hX])).map ((HodgeAtoms.Stack.dmDerivedPullbackIdentityIso X hX).inv.app C) := by
    rw [hθhom]
    simp only [dmStackDerivedPullback]
    rw [Stacks.AlgebraicGeometry.mateEquiv_whiskerTop_eq,
      Stacks.AlgebraicGeometry.mateEquiv_whiskerBottom_eq]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc]
  have hunit : (mateEquiv (derivedPullbackDirectImageAdjunction _ _
        E[f,hS,hX]).derivedAdj (derivedPullbackDirectImageAdjunction _ _
        E[f,hS,hX]).derivedAdj
      ((Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv)).app C = 𝟙 _ := by
    simp [CategoryTheory.mateEquiv_apply, CategoryTheory.Adjunction.right_triangle_components]
  rw [hmateapp, hunit]
  simp [← Functor.map_comp]

end HodgeAtoms

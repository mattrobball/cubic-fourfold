module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.derived.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_comp.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory dmModulePullback_additive
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Lm" => dmModulePullback
local notation "Free" Z:max => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

/-- A chain isomorphism on the common space whose pullback to the common cover
is, in every degree, the comparison through one complex, presents a derived
comparison with the same property. -/
theorem commonSource_of_chainIso {X Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X)
    (hZ : IsDeligneMumford Z) (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂)
    (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂) (hW : IsDeligneMumford W)
    {g₁ : StackInGroupoids.Hom Z Z₁} {g₂ : StackInGroupoids.Hom Z Z₂}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X} {p₂ : StackInGroupoids.Hom P₂ X}
    {π : StackInGroupoids.Hom W Z} {u₁ : StackInGroupoids.Hom W P₁} {u₂ : StackInGroupoids.Hom W P₂}
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X) ≅ u₁ ≫ p₁)
    (R₁ : CochainComplex (DifferentialStackModules Z₁) ℤ)
    (R₂ : CochainComplex (DifferentialStackModules Z₂) ℤ)
    (E : CochainComplex (DifferentialStackModules X) ℤ)
    (lo₁ : R₁.IsStrictlyGE (-1)) (hi₁ : R₁.IsStrictlyLE 0)
    (lo₂ : R₂.IsStrictlyGE (-1)) (hi₂ : R₂.IsStrictlyLE 0)
    (lo : E.IsStrictlyGE (-1)) (hi : E.IsStrictlyLE 0)
    (neg₁ : (Free Z₁) (R₁.X (-1))) (zero₁ : (Free Z₁) (R₁.X 0))
    (neg₂ : (Free Z₂) (R₂.X (-1))) (zero₂ : (Free Z₂) (R₂.X 0))
    (neg : (Free X) (E.X (-1))) (zero : (Free X) (E.X 0))
    (j₁ : (Lf q₁ hZ₁ hP₁).obj (DerivedCategory.Q.obj R₁) ≅ (Lf p₁ hX hP₁).obj (DerivedCategory.Q.obj E))
    (j₂ : (Lf q₂ hZ₂ hP₂).obj (DerivedCategory.Q.obj R₂) ≅ (Lf p₂ hX hP₂).obj (DerivedCategory.Q.obj E))
    (c₁ : ((Lm q₁ hZ₁ hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁ ≅
      ((Lm p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    (c₂ : ((Lm q₂ hZ₂ hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂ ≅
      ((Lm p₂ hX hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
    (hc₁ : (dmCochainPullbackComparison q₁ hZ₁ hP₁).app R₁ ≫ DerivedCategory.Q.map c₁.hom =
      j₁.hom ≫ (dmCochainPullbackComparison p₁ hX hP₁).app E)
    (hc₂ : (dmCochainPullbackComparison q₂ hZ₂ hP₂).app R₂ ≫ DerivedCategory.Q.map c₂.hom =
      j₂.hom ≫ (dmCochainPullbackComparison p₂ hX hP₂).app E)
    (e : ((Lm g₂ hZ₂ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂ ≅
      ((Lm g₁ hZ₁ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁)
    (he : ∀ n : ℤ, (Lm π hZ hW).map (e.hom.f n) ≫
        (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app (R₁.X n) ≫
        (Lm u₁ hP₁ hW).map (c₁.hom.f n) =
      (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app (R₂.X n) ≫
        (Lm u₂ hP₂ hW).map (c₂.hom.f n) ≫
        (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app (E.X n)) :
    ∃ j : (Lf g₂ hZ₂ hZ).obj (DerivedCategory.Q.obj R₂) ≅ (Lf g₁ hZ₁ hZ).obj (DerivedCategory.Q.obj R₁),
      Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism g₂ hZ₂ hZ)
        (inducedEtaleRingedToposMorphism g₁ hZ₁ hZ) R₂ R₁ j ∧
      (Lf π hZ hW).map j.hom ≫
          (dmDerivedPullbackSquareOfTwoCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app _ ≫
          (Lf u₁ hP₁ hW).map j₁.hom =
        (dmDerivedPullbackSquareOfTwoCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app _ ≫
          (Lf u₂ hP₂ hW).map j₂.hom ≫
          (dmDerivedPullbackSquareOfTwoCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW).hom.app _ := by
  simp only [dmCochainPullbackComparison_app_eq] at hc₁ hc₂
  haveI : IsIso (dmPullbackCochainComparison g₂ hZ₂ hZ R₂) :=
    dmPullbackCochainComparison_isIso_of_bounded g₂ hZ₂ hZ R₂ lo₂ hi₂ neg₂ zero₂
  haveI : IsIso (dmPullbackCochainComparison g₁ hZ₁ hZ R₁) :=
    dmPullbackCochainComparison_isIso_of_bounded g₁ hZ₁ hZ R₁ lo₁ hi₁ neg₁ zero₁
  haveI : IsIso (dmPullbackCochainComparison p₁ hX hP₁ E) :=
    dmPullbackCochainComparison_isIso_of_bounded p₁ hX hP₁ E lo hi neg zero
  have hj : (asIso (dmPullbackCochainComparison g₂ hZ₂ hZ R₂) ≪≫
        asIso (DerivedCategory.Q.map e.hom) ≪≫
        (asIso (dmPullbackCochainComparison g₁ hZ₁ hZ R₁)).symm).hom ≫
      dmPullbackCochainComparison g₁ hZ₁ hZ R₁ =
    dmPullbackCochainComparison g₂ hZ₂ hZ R₂ ≫ DerivedCategory.Q.map e.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  refine ⟨asIso (dmPullbackCochainComparison g₂ hZ₂ hZ R₂) ≪≫
      asIso (DerivedCategory.Q.map e.hom) ≪≫
      (asIso (dmPullbackCochainComparison g₁ hZ₁ hZ R₁)).symm, ?_, ?_⟩
  · exact isPresentedPullbackIso_of_dmPullbackCochainComparison g₂ g₁ hZ₂ hZ hZ₁ R₂ R₁ _ e hj.symm
  · haveI : IsIso ((dmStackDerivedPullback u₁ hP₁ hW).map
          (dmPullbackCochainComparison p₁ hX hP₁ E) ≫
        dmPullbackCochainComparison u₁ hP₁ hW
          (((dmModulePullback p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) := by
      have h := dmCochainComparisonComp hX hP₁ hW p₁ u₁ E
      simp only [dmCochainPullbackComparison_app_eq] at h
      haveI : IsIso (dmPullbackCochainComparison (u₁.vcomp p₁) hX hW E) :=
        dmPullbackCochainComparison_isIso_of_bounded (u₁.vcomp p₁) hX hW E lo hi neg zero
      haveI : IsIso ((dmDerivedPullbackCompIso p₁ u₁ hX hP₁ hW).hom.app
            (DerivedCategory.Q.obj E) ≫
          (dmStackDerivedPullback u₁ hP₁ hW).map (dmPullbackCochainComparison p₁ hX hP₁ E) ≫
          dmPullbackCochainComparison u₁ hP₁ hW
            (((dmModulePullback p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) := by
        rw [h]; infer_instance
      exact IsIso.of_isIso_comp_left
        ((dmDerivedPullbackCompIso p₁ u₁ hX hP₁ hW).hom.app (DerivedCategory.Q.obj E))
        ((dmStackDerivedPullback u₁ hP₁ hW).map (dmPullbackCochainComparison p₁ hX hP₁ E) ≫
          dmPullbackCochainComparison u₁ hP₁ hW
            (((dmModulePullback p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E))
    apply (cancel_mono ((dmStackDerivedPullback u₁ hP₁ hW).map
          (dmPullbackCochainComparison p₁ hX hP₁ E) ≫
        dmPullbackCochainComparison u₁ hP₁ hW
          (((dmModulePullback p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E))).mp
    simp only [Category.assoc]
    have hstep1x : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : (dmStackDerivedPullback u₁ hP₁ hW).obj (DerivedCategory.Q.obj
          (((dmModulePullback p₁ hX hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) ⟶ Z),
        (dmStackDerivedPullback u₁ hP₁ hW).map j₁.hom ≫
          (dmStackDerivedPullback u₁ hP₁ hW).map (dmPullbackCochainComparison p₁ hX hP₁ E) ≫ x =
        (dmStackDerivedPullback u₁ hP₁ hW).map (dmPullbackCochainComparison q₁ hZ₁ hP₁ R₁) ≫
          (dmStackDerivedPullback u₁ hP₁ hW).map (DerivedCategory.Q.map c₁.hom) ≫ x := by
      intro Z x
      rw [← Category.assoc, ← Functor.map_comp, ← hc₁, Functor.map_comp, Category.assoc]
    have hstep2x : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : (dmStackDerivedPullback u₂ hP₂ hW).obj (DerivedCategory.Q.obj
          (((dmModulePullback p₂ hX hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) ⟶ Z),
        (dmStackDerivedPullback u₂ hP₂ hW).map j₂.hom ≫
          (dmStackDerivedPullback u₂ hP₂ hW).map (dmPullbackCochainComparison p₂ hX hP₂ E) ≫ x =
        (dmStackDerivedPullback u₂ hP₂ hW).map (dmPullbackCochainComparison q₂ hZ₂ hP₂ R₂) ≫
          (dmStackDerivedPullback u₂ hP₂ hW).map (DerivedCategory.Q.map c₂.hom) ≫ x := by
      intro Z x
      rw [← Category.assoc, ← Functor.map_comp, ← hc₂, Functor.map_comp, Category.assoc]
    have hnat2x : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : DerivedCategory.Q.obj
          (((dmModulePullback u₂ hP₂ hW).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((dmModulePullback p₂ hX hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) ⟶ Z),
        (dmStackDerivedPullback u₂ hP₂ hW).map (DerivedCategory.Q.map c₂.hom) ≫
          dmPullbackCochainComparison u₂ hP₂ hW
            (((dmModulePullback p₂ hX hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) ≫ x =
        dmPullbackCochainComparison u₂ hP₂ hW
            (((dmModulePullback q₂ hZ₂ hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂) ≫
          DerivedCategory.Q.map
            (((dmModulePullback u₂ hP₂ hW).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂.hom) ≫
          x := by
      intro Z x
      rw [← Category.assoc, dmPullbackCochainComparison_naturality u₂ hP₂ hW c₂.hom, Category.assoc]
    have hnatπx : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : DerivedCategory.Q.obj
          (((dmModulePullback π hZ hW).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((dmModulePullback g₁ hZ₁ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁)) ⟶ Z),
        (dmStackDerivedPullback π hZ hW).map (DerivedCategory.Q.map e.hom) ≫
          dmPullbackCochainComparison π hZ hW
            (((dmModulePullback g₁ hZ₁ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁) ≫ x =
        dmPullbackCochainComparison π hZ hW
            (((dmModulePullback g₂ hZ₂ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂) ≫
          DerivedCategory.Q.map
            (((dmModulePullback π hZ hW).mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom) ≫ x := by
      intro Z x
      rw [← Category.assoc, dmPullbackCochainComparison_naturality π hZ hW e.hom, Category.assoc]
    have hjx : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : (dmStackDerivedPullback π hZ hW).obj (DerivedCategory.Q.obj
          (((dmModulePullback g₁ hZ₁ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁)) ⟶ Z),
        (dmStackDerivedPullback π hZ hW).map
            (asIso (dmPullbackCochainComparison g₂ hZ₂ hZ R₂) ≪≫
              asIso (DerivedCategory.Q.map e.hom) ≪≫
              (asIso (dmPullbackCochainComparison g₁ hZ₁ hZ R₁)).symm).hom ≫
          (dmStackDerivedPullback π hZ hW).map (dmPullbackCochainComparison g₁ hZ₁ hZ R₁) ≫ x =
        (dmStackDerivedPullback π hZ hW).map (dmPullbackCochainComparison g₂ hZ₂ hZ R₂) ≫
          (dmStackDerivedPullback π hZ hW).map (DerivedCategory.Q.map e.hom) ≫ x := by
      intro Z x
      rw [← Category.assoc, ← Functor.map_comp, hj, Functor.map_comp, Category.assoc]
    have hsq1x : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : DerivedCategory.Q.obj
          (((dmModulePullback u₁ hP₁ hW).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((dmModulePullback q₁ hZ₁ hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁)) ⟶ Z),
        (dmDerivedPullbackSquareOfTwoCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW).hom.app
            (DerivedCategory.Q.obj R₁) ≫
          (dmStackDerivedPullback u₁ hP₁ hW).map (dmPullbackCochainComparison q₁ hZ₁ hP₁ R₁) ≫
          dmPullbackCochainComparison u₁ hP₁ hW
            (((dmModulePullback q₁ hZ₁ hP₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁) ≫ x =
        (dmStackDerivedPullback π hZ hW).map (dmPullbackCochainComparison g₁ hZ₁ hZ R₁) ≫
          dmPullbackCochainComparison π hZ hW
            (((dmModulePullback g₁ hZ₁ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₁) ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex
              (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW) (ComplexShape.up ℤ)).hom.app R₁) ≫
          x := by
      intro Z x
      nth_rewrite 2 [← Category.assoc]
      nth_rewrite 1 [← Category.assoc]
      rw [dmPullbackCochainComparison_square g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW R₁,
        Category.assoc, Category.assoc]
    have hsq2x : ∀ {Z : DerivedCategory (DifferentialStackModules W)}
        (x : DerivedCategory.Q.obj
          (((dmModulePullback u₂ hP₂ hW).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((dmModulePullback q₂ hZ₂ hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂)) ⟶ Z),
        (dmDerivedPullbackSquareOfTwoCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW).hom.app
            (DerivedCategory.Q.obj R₂) ≫
          (dmStackDerivedPullback u₂ hP₂ hW).map (dmPullbackCochainComparison q₂ hZ₂ hP₂ R₂) ≫
          dmPullbackCochainComparison u₂ hP₂ hW
            (((dmModulePullback q₂ hZ₂ hP₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂) ≫ x =
        (dmStackDerivedPullback π hZ hW).map (dmPullbackCochainComparison g₂ hZ₂ hZ R₂) ≫
          dmPullbackCochainComparison π hZ hW
            (((dmModulePullback g₂ hZ₂ hZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj R₂) ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex
              (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW) (ComplexShape.up ℤ)).hom.app R₂) ≫
          x := by
      intro Z x
      nth_rewrite 2 [← Category.assoc]
      nth_rewrite 1 [← Category.assoc]
      rw [dmPullbackCochainComparison_square g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW R₂,
        Category.assoc, Category.assoc]
    have hchain : ((dmModulePullback π hZ hW).mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom ≫
          (NatIso.mapHomologicalComplex
            (dmModuleSquareOfCell g₁ π q₁ u₁ σ₁ hZ₁ hZ hP₁ hW) (ComplexShape.up ℤ)).hom.app R₁ ≫
          ((dmModulePullback u₁ hP₁ hW).mapHomologicalComplex (ComplexShape.up ℤ)).map c₁.hom =
        (NatIso.mapHomologicalComplex
            (dmModuleSquareOfCell g₂ π q₂ u₂ σ₂ hZ₂ hZ hP₂ hW) (ComplexShape.up ℤ)).hom.app R₂ ≫
          ((dmModulePullback u₂ hP₂ hW).mapHomologicalComplex (ComplexShape.up ℤ)).map c₂.hom ≫
          (NatIso.mapHomologicalComplex
            (dmModuleSquareOfCell p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW) (ComplexShape.up ℤ)).hom.app E := by
      apply HomologicalComplex.hom_ext
      intro n
      exact he n
    rw [dmPullbackCochainComparison_square p₂ u₂ p₁ u₁ κ hX hP₂ hP₁ hW E,
      hstep2x, hnat2x, hsq2x, hstep1x,
      dmPullbackCochainComparison_naturality u₁ hP₁ hW c₁.hom,
      hsq1x, hjx, hnatπx,
      ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
      ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, hchain]

end HodgeAtoms

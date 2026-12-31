module
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_affine_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_slice_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_slice_presentation
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false

universe u

theorem sliceChartDerived_presentation_transport
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hInv : (HomologicalComplex.quasiIso (DifferentialStackModules X)
        (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙
        @DerivedCategory.Q (SheafOfModules.{1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))) _ _
            (HasDerivedCategory.standard _)))
    (W : DerivedCategory (DifferentialStackModules X))
    {a b : ℤ}
    (E0 : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing
        (ofAlgSpace Z.V).toSchPseudofunctor))) ℤ)
    (hb : ∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (E0.X n))
    (hf : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace Z.V).toSchPseudofunctor)) (E0.X n))
    (e0 : (sliceChartDerivedFunctor hX Z).obj W ≅
      (@DerivedCategory.Q (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace Z.V).toSchPseudofunctor))) _ _
          (HasDerivedCategory.standard _)).obj E0) :
    ∃ (E : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (E.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)) (E.X n)) ∧
      Nonempty ((Localization.lift
          (((SheafOfModules.overFunctor.{1}
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).mapHomologicalComplex
              (ComplexShape.up ℤ)) ⋙
            @DerivedCategory.Q (SheafOfModules.{1}
              (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))) _ _
                (HasDerivedCategory.standard _))
          hInv
          (@DerivedCategory.Q (DifferentialStackModules X) _ _
            (HasDerivedCategory.standard _))).obj W ≅
        (@DerivedCategory.Q (SheafOfModules.{1}
          (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))) _ _
            (HasDerivedCategory.standard _)).obj E) := by
  classical
  let R_X := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let R_Z := ringCatSheaf (structureSheafCommRing
    (ofAlgSpace Z.V).toSchPseudofunctor)
  let F := SheafOfModules.overFunctor.{1} R_X Z
  let N := normalChartSliceModules hX Z
  haveI hlimF : Limits.PreservesFiniteLimits F := (sliceModuleRestriction_exact R_X Z).1.1
  haveI hcolF : Limits.PreservesFiniteColimits F := (sliceModuleRestriction_exact R_X Z).1.2
  haveI haddF : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hEqN : N.IsEquivalence := normalChartSliceModules_isEquivalence_general hX Z
  haveI hlimN : Limits.PreservesFiniteLimits N := inferInstance
  haveI hcolN : Limits.PreservesFiniteColimits N := inferInstance
  haveI haddN : N.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI hlimFN : Limits.PreservesFiniteLimits (F ⋙ N) :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hlimF hlimN
  haveI hcolFN : Limits.PreservesFiniteColimits (F ⋙ N) :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hcolF hcolN
  haveI haddFN : (F ⋙ N).Additive :=
    @Stacks.additive_comp _ _ _ _ _ _ _ _ _ _ _ haddF haddN
  let eN : SheafOfModules.{1} (R_X.over Z) ≌ SheafOfModules.{1} R_Z := N.asEquivalence
  let G := eN.inverse
  haveI : eN.functor.Additive := haddN
  haveI haddG : G.Additive := CategoryTheory.Equivalence.inverse_additive eN
  haveI : G.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive G
  let E : CochainComplex (SheafOfModules.{1} (R_X.over Z)) ℤ :=
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj E0
  refine ⟨E, ?_, ?_, ?_⟩
  · intro n hn
    exact G.map_isZero (hb n hn)
  · intro n hna hnb
    exact HodgeAtoms.normalChartSliceModules_inverse_isFiniteLocallyFree
      hX Z (E0.X n) (hf n hna hnb)
  · let Q0 := @DerivedCategory.Q (SheafOfModules.{1} R_X) _ _
      (HasDerivedCategory.standard _)
    let QA := @DerivedCategory.Q (SheafOfModules.{1} (R_X.over Z)) _ _
      (HasDerivedCategory.standard _)
    let QZ := @DerivedCategory.Q (SheafOfModules.{1} R_Z) _ _
      (HasDerivedCategory.standard _)
    let LA := Localization.lift
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QA) hInv Q0
    have hMapA : F.mapDerivedCategory.obj W ≅ LA.obj W := by
      let K := Q0.objPreimage W
      let hK := Q0.objObjPreimageIso W
      calc
        F.mapDerivedCategory.obj W
            ≅ F.mapDerivedCategory.obj (Q0.obj K) :=
              F.mapDerivedCategory.mapIso hK.symm
        _ ≅ QA.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
              (Functor.mapDerivedCategoryFactors (F := F)).app K
        _ ≅ LA.obj (Q0.obj K) :=
              ((Localization.fac
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QA)
                hInv Q0).app K).symm
        _ ≅ LA.obj W := LA.mapIso hK
    have hslice : sliceChartDerivedFunctor hX Z = (F ⋙ N).mapDerivedCategory := rfl
    let eComp := Functor.mapDerivedCategoryCompIso F N
    have hToE0 : N.mapDerivedCategory.obj (F.mapDerivedCategory.obj W) ≅ QZ.obj E0 := by
      rw [hslice] at e0
      exact (eComp.app W) ≪≫ e0
    have hRight : eN.mapDerivedCategory.inverse.obj (QZ.obj E0) ≅ QA.obj E := by
      rw [CategoryTheory.Equivalence.mapDerivedCategory_inverse]
      exact (Functor.mapDerivedCategoryFactors (F := G)).app E0
    have hToE0' : eN.mapDerivedCategory.functor.obj (F.mapDerivedCategory.obj W) ≅ QZ.obj E0 := by
      rw [CategoryTheory.Equivalence.mapDerivedCategory_functor]
      exact hToE0
    have hFtoE : F.mapDerivedCategory.obj W ≅ QA.obj E :=
      eN.mapDerivedCategory.unitIso.app (F.mapDerivedCategory.obj W) ≪≫
        eN.mapDerivedCategory.inverse.mapIso hToE0' ≪≫ hRight
    exact ⟨hMapA.symm ≪≫ hFtoE⟩

end HodgeAtoms.Stack

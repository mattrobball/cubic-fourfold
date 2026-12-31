module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The structure sheaf in degree zero is K-flat with flat terms. -/
@[blueprint "scheme_structure_sheaf_kflat"]
theorem schemeStructureSheafInKFlatSubcategory (Y : Scheme.{u}) :
    letI : MonoidalPreadditive Y.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    CochainComplex.IsKFlat
      ((CochainComplex.singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf)) ∧
      ∀ k, _root_.Flat.{u} Y.sheaf
        (((CochainComplex.singleFunctor Y.Modules 0).obj
          (SheafOfModules.unit Y.ringCatSheaf)).X k) := by
  let _ : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  let U := SheafOfModules.unit Y.ringCatSheaf
  have hflat : _root_.Flat.{u} Y.sheaf U := by
    change exactFunctor Y.Modules Y.Modules (tensorLeft U)
    apply (exactFunctor Y.Modules Y.Modules).prop_of_iso
      (MonoidalCategory.leftUnitorNatIso Y.Modules).symm
    exact (exactFunctor_iff (C := Y.Modules) (D := Y.Modules) (𝟭 Y.Modules)).2
      ⟨by infer_instance, by infer_instance⟩
  have hK : CochainComplex.IsKFlat ((CochainComplex.singleFunctor Y.Modules 0).obj U) := by
    change CochainComplex.IsKFlat
      (HomologicalComplex.tensorUnit Y.Modules (ComplexShape.up ℤ))
    exact CochainComplex.isKFlat_tensorUnit
  refine ⟨hK, ?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    exact (exactFunctor Y.Modules Y.Modules).prop_of_iso
      ((tensoringLeft Y.Modules).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 U).symm) hflat
  · have hz : IsZero
        (((CochainComplex.singleFunctor Y.Modules 0).obj U).X k) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 U k hk
    let z : Y.Modules := HasZeroObject.zero.choose
    have hzero : _root_.Flat.{u} Y.sheaf z := by
      change exactFunctor Y.Modules Y.Modules (tensorLeft z)
      let F : Y.Modules ⥤ Y.Modules := tensorLeft z
      have hF : IsZero F := by
        apply Functor.isZero
        intro X
        have hcur : IsZero ((curriedTensor Y.Modules).obj z) :=
          (curriedTensor Y.Modules).map_isZero (isZero_zero Y.Modules)
        exact hcur.obj X
      let : PreservesLimits F := by
        constructor
        intro J
        exact F.preservesLimitsOfShape_of_isZero hF J
      let : PreservesColimits F := by
        constructor
        intro J
        exact F.preservesColimitsOfShape_of_isZero hF J
      exact (exactFunctor_iff (C := Y.Modules) (D := Y.Modules) F).2
        ⟨inferInstance, inferInstance⟩
    exact (exactFunctor Y.Modules Y.Modules).prop_of_iso
      ((tensoringLeft Y.Modules).mapIso (hz.iso (isZero_zero Y.Modules)).symm) hzero

end AlgebraicGeometry.Scheme.Modules

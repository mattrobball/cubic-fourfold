module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_projection_formula_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

/-- The scheme projection formula in the ambient stack derived category. -/
theorem schemeStackProjectionIso_of_quasicoherent
    {C B : Scheme.{0}} (k : C ⟶ B)
    [CompactSpace C] [CompactSpace B] [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    [IsProper k] [Flat k] [LocallyOfFinitePresentation k]
    (hB' : IsDeligneMumford (schemeStack B)) (hC' : IsDeligneMumford (schemeStack C))
    (H_U : Mod[schemeStack C]) (hH : H_U.IsQuasicoherent)
    (K : DerivedCategory.{1} (Mod[schemeStack B])) (hKle : ∃ n : ℤ, K.IsLE n)
    (hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    IsIso ((canonicalProjectionMorphism.{1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap k) hB' hC')).1
      ((DerivedCategory.singleFunctor (Mod[schemeStack C]) 0).obj H_U) K) := by
  let νm := inducedEtaleRingedToposMorphism (schemeStackMap k) hB' hC'
  let eU := structureSheafComparison (schemeStack C)
  let H' := (SheafOfModules.restrictScalars.{1} eU.inv).obj H_U
  have hH' : H'.IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso eU.symm hH
  obtain ⟨cancelIso, -⟩ := sheafOfModules_restrictScalars_cancel_iso eU H_U
  let A := (DerivedCategory.singleFunctor (Mod[schemeStack C]) 0).obj H_U
  obtain ⟨E_C, hEqc, hEbound, ⟨hkIso0⟩⟩ :=
    chartSchemeQCBoundAux hB' K hKle hKqc
  let eSize := Localization.uniq
    (DerivedCategory.Q.{1} (C := SheafOfModules.{1} (Oet (schemeStack B))))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  let comparisonT := structureSheafDerivedModuleEquivalence (schemeStack B) hB'
  let eRingS := Classical.choose
    (Classical.choose_spec (Classical.choose_spec comparisonT))
  let eSch := eSize.trans eRingS.symm
  have hkIso : eSch.inverse.obj E_C ≅ K := hkIso0
  -- the scheme projection formula on the chart curve
  let Ew : DerivedCategory.{1} (SheafOfModules.{1} (Oet (schemeStack C))) :=
    ((DerivedCategory.singleFunctor _ 0).obj
      ((SheafOfModules.restrictScalars.{1} eU.hom).obj H'))⟦(0 : ℤ)⟧
  have hsc := HodgeAtoms.schemeLineProjectionFormula_of_isQuasicoherent k H' hH' 0 ⟨E_C, hEqc⟩ hEbound
  obtain ⟨hsrc, htgt, hiso⟩ := hsc
  haveI := hiso
  haveI hisoC : IsIso (eSch.functor.map
      ((canonicalProjectionMorphism.{1} _ _ νm).1 Ew (eSch.inverse.obj E_C))) :=
    Functor.map_isIso (qcDerivedSubcategory (schemeStack B).toSchPseudofunctor).ι
      (ObjectProperty.homMk
        (X := ⟨eSch.functor.obj ((unboundedTotalDirectImage νm).obj Ew ⊗
          eSch.inverse.obj E_C), hsrc⟩)
        (Y := ⟨eSch.functor.obj
          ((unboundedTotalDirectImage νm).obj
            (Ew ⊗ (ringedToposTotalLeftPullback.{1} _ _ νm).obj
              (eSch.inverse.obj E_C))), htgt⟩)
        (eSch.functor.map
          ((canonicalProjectionMorphism.{1} _ _ νm).1 Ew (eSch.inverse.obj E_C))))
  haveI := eSch.isEquivalence_functor
  haveI hg : IsIso ((canonicalProjectionMorphism.{1} _ _ νm).1 Ew
      (eSch.inverse.obj E_C)) :=
    isIso_of_fully_faithful eSch.functor _
  let lineIsoSch : A ≅ Ew :=
    ((DerivedCategory.singleFunctor _ 0).mapIso cancelIso).symm ≪≫
      (shiftFunctorZero _ ℤ).symm.app _
  have hnatE := (canonicalProjectionMorphism.{1} _ _ νm).2.2.1 lineIsoSch.hom
    (eSch.inverse.obj E_C)
  haveI hgE : IsIso ((canonicalProjectionMorphism.{1} _ _ νm).1
      A (eSch.inverse.obj E_C)) :=
    IsIso.of_isIso_fac_right hnatE
  have hnatK := (canonicalProjectionMorphism.{1} _ _ νm).2.2.2
    A hkIso.hom
  haveI hgK : IsIso ((canonicalProjectionMorphism.{1} _ _ νm).1
      A (K)) :=
    IsIso.of_isIso_fac_left hnatK.symm
  exact hgK

end HodgeAtoms.Stack

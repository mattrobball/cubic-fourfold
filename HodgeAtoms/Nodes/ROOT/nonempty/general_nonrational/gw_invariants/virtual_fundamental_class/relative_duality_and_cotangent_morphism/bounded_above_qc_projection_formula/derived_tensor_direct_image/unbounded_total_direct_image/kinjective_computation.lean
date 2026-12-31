module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_right_derived_unit_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Mathlib's native total right-derived direct image is computed on every
K-injective replacement by applying the existing module direct image degreewise.
The comparison uses the canonical unit of the native total right-derived functor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation"]
theorem kinjective_computation
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    (X : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ) :
    ∃ (hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive),
      let F₀ := @Functor.mapHomologicalComplex ℤ _ _ _ _ _ _
        (CategoryTheory.Sheaf.moduleDirectImage φ)
        (Functor.preservesZeroMorphisms_of_additive
          (CategoryTheory.Sheaf.moduleDirectImage φ)) (ComplexShape.up ℤ)
      let Qₛ : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ ⥤
          DerivedCategory (SheafOfModules (ringCatSheaf S)) := DerivedCategory.Q
      let Qᵣ : CochainComplex (SheafOfModules (ringCatSheaf R)) ℤ ⥤
          DerivedCategory (SheafOfModules (ringCatSheaf R)) := DerivedCategory.Q
      let F := F₀ ⋙ Qᵣ
      let W := HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)
      ∃ (hDerived : F.HasRightDerivedFunctor W),
        let derivedDirectImage := F.totalRightDerived Qₛ W
        let unit := F.totalRightDerivedUnit Qₛ W
        ∃ (I : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ)
          (i : X ⟶ I), QuasiIso i ∧ CochainComplex.IsKInjective I ∧
          ∀ (I' : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ)
            (i' : X ⟶ I') (hi' : QuasiIso i')
            (hI' : CochainComplex.IsKInjective I'),
            letI : CochainComplex.IsKInjective I' := hI'
            ∃ (hUnit : IsIso (unit.app I')),
              letI : IsIso (unit.app I') := hUnit
              ∃ (comparison : derivedDirectImage.obj (Qₛ.obj X) ≅
                Qᵣ.obj (F₀.obj I')),
                comparison.hom = derivedDirectImage.map (Qₛ.map i') ≫
                  (asIso (unit.app I')).inv := by
  have hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive := Child1 φ
  refine ⟨hAdd, ?_⟩
  intro F₀ Qₛ Qᵣ F W
  have hRep : ∀ X : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ,
      ∃ (I : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ) (i : X ⟶ I),
        QuasiIso i ∧ CochainComplex.IsKInjective I :=
    fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
  let G := CategoryTheory.Sheaf.moduleDirectImage φ
  let Th : HomotopyCategory (SheafOfModules (ringCatSheaf S)) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let e : HomotopyCategory.quotient (SheafOfModules (ringCatSheaf S)) (ComplexShape.up ℤ) ⋙ Th ≅
      F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
        DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F₀
        (DerivedCategory.quotientCompQhIso (SheafOfModules (ringCatSheaf R)))
  obtain ⟨hDerived, hIso⟩ := HodgeAtoms.rightDerived_of_kInjective_replacement hRep F Th e
  refine ⟨hDerived, ?_⟩
  intro derivedDirectImage unit
  obtain ⟨I, i, hi, hI⟩ := hRep X
  refine ⟨I, i, hi, hI, ?_⟩
  intro I' i' hi' hI'
  have hU : IsIso (unit.app I') := @hIso I' hI'
  refine ⟨hU, ?_⟩
  have hQ : IsIso (Qₛ.map i') := Localization.inverts Qₛ W i' hi'
  exact ⟨derivedDirectImage.mapIso (asIso (Qₛ.map i')) ≪≫ (asIso (unit.app I')).symm, rfl⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

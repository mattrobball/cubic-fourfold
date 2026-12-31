module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import StacksFrontier.Homology.KFlat.BifunctorSingleBothFactors
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

namespace HodgeAtoms.Stack

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

set_option linter.style.haveILetI false in
/-- The single-object functor to the derived category of sheaves of modules over a ringed
site sends the native tensor product of two flat module sheaves to the derived tensor
product of their single objects, for the monoidal structure `derived_monoidal_structure`. -/
noncomputable def singleTensorIso (A B : SheafOfModules.{u} (ringCatSheaf R))
    (hA : Flat R A) (hB : Flat R B) :
    letI := derived_monoidal_structure R
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (A ⊗ B) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj A ⊗
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj B := by
  letI := derived_monoidal_structure R
  have hKf : CochainComplex.IsKFlat ((HomologicalComplex.single
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj A) ∧
      ∀ i, Flat R (((HomologicalComplex.single (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ) 0).obj A).X i) := by
    refine ⟨?_, ?_⟩
    · haveI : PreservesFiniteLimits (tensorLeft A) :=
        CategoryTheory.exactFunctor.preservesFiniteLimits hA
      haveI : PreservesFiniteColimits (tensorLeft A) :=
        CategoryTheory.exactFunctor.preservesFiniteColimits hA
      exact CochainComplex.isKFlat_single_of_flat A 0
    · intro i
      rcases eq_or_ne i 0 with rfl | hi
      · rw [HomologicalComplex.single_obj_X_self]
        exact hA
      · exact CategoryTheory.Sheaf.isZero_flat R _
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i hi)
  have hMf : CochainComplex.IsKFlat ((HomologicalComplex.single
        (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj B) ∧
      ∀ i, Flat R (((HomologicalComplex.single (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ) 0).obj B).X i) := by
    refine ⟨?_, ?_⟩
    · haveI : PreservesFiniteLimits (tensorLeft B) :=
        CategoryTheory.exactFunctor.preservesFiniteLimits hB
      haveI : PreservesFiniteColimits (tensorLeft B) :=
        CategoryTheory.exactFunctor.preservesFiniteColimits hB
      exact CochainComplex.isKFlat_single_of_flat B 0
    · intro i
      rcases eq_or_ne i 0 with rfl | hi
      · rw [HomologicalComplex.single_obj_X_self]
        exact hB
      · exact CategoryTheory.Sheaf.isZero_flat R _
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 B i hi)
  have e := ringedSiteDerivedFlatTensorIso R _ _ hKf hMf
  have c := Stacks.CochainComplex.KFlatBifunctor.mapBifunctorSingleBothIso
    (curriedTensor (SheafOfModules.{u} (ringCatSheaf R))) A B
  exact (e ≪≫ (DerivedCategory.Q.mapIso c)).symm

set_option linter.style.haveILetI false in
/-- The single object of the monoidal unit of sheaves of modules over a ringed site is the
tensor unit of the derived category, for the monoidal structure `derived_monoidal_structure`. -/
noncomputable def singleUnitIso :
    letI := derived_monoidal_structure R
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≅
      𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
  letI := derived_monoidal_structure R
  by
    exact (DerivedCategory.quotientCompQhIso _).symm.app _

/-- The single-object functor to the derived category of sheaves of modules over a ringed
site sends the tensor product of two finite locally free module sheaves to the derived tensor
product of their single objects, for the monoidal structure `derived_monoidal_structure`. -/
noncomputable def singleTensorIsoOfIsFiniteLocallyFree
    (A B : SheafOfModules.{u} (ringCatSheaf R))
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) A)
    (hB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) B) :
    letI := derived_monoidal_structure R
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (A ⊗ B) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj A ⊗
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj B :=
  singleTensorIso R A B
    (CategoryTheory.Sheaf.isFiniteLocallyFree_flat R A hA)
    (CategoryTheory.Sheaf.isFiniteLocallyFree_flat R B hB)

end HodgeAtoms.Stack


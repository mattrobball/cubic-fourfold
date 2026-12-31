module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftComplexes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child1
import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.HomotopyCofiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
public import StacksFrontier.Homology.MapHomologicalComplexMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import StacksFrontier.CategoryTheory.Localization.MonoidalLiftUnique
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.Monoidal

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.monoidalClosed

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace NativeZariskiLiftAssembly

/-! ### The generic flat-subcategory localization -/

section GenericLocalization

universe u w

/-- The flat-term K-flat property on integer-indexed cochain complexes of sheaves of modules. -/
abbrev FlatKFlatOf {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    ObjectProperty (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :=
  fun K => CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat R (K.X n)

/-- The flat-term K-flat property on the homotopy category. -/
abbrev PKOf {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
  fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, _root_.Flat R (X.as.X n)

/-- The homotopy-category flat-term K-flat subcategory agrees with the complex-level one. -/
noncomputable def pcEquivFlatKFlatOf {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    ((PKOf R).inverseImage
        (HomotopyCategory.quotient (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))).FullSubcategory ≌
      (FlatKFlatOf R).FullSubcategory := by
  have hPc : ∀ X, ((PKOf R).inverseImage
        (HomotopyCategory.quotient (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))) X ↔
      FlatKFlatOf R X := by
    intro X
    change (CochainComplex.IsKFlat ((HomotopyCategory.quotient (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ)).obj X).as ∧ ∀ n, _root_.Flat R
          (((HomotopyCategory.quotient (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).obj X).as.X n)) ↔
      (CochainComplex.IsKFlat X ∧ ∀ n, _root_.Flat R (X.X n))
    rw [HomotopyCategory.quotient_obj_as]
  refine
    { functor :=
        { obj := fun X => ⟨X.obj, (hPc X.obj).1 X.property⟩
          map := fun f => ObjectProperty.homMk f.hom }
      inverse :=
        { obj := fun X => ⟨X.obj, (hPc X.obj).2 X.property⟩
          map := fun f => ObjectProperty.homMk f.hom }
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }

/-- The quotient of flat-term K-flat complexes is a localization at quasi-isomorphisms. -/
theorem flatSubcategoryQ_isLocalization {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    ((FlatKFlatOf R).ι ⋙ DerivedCategory.Q).IsLocalization
      ((HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).inverseImage
        (FlatKFlatOf R).ι) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let K := HomotopyCategory A (ComplexShape.up ℤ)
  let P : ObjectProperty K := fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, _root_.Flat R (X.as.X n)
  let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Pc := P.inverseImage q
  let qp : Pc.FullSubcategory ⥤ P.FullSubcategory :=
    (PKOf R).lift (Pc.ι ⋙ q) (fun X => X.property)
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage Pc.ι
  have hloc : (qp ⋙ (P.ι ⋙ DerivedCategory.Qh)).IsLocalization W :=
    flatCochainLocalization (R := R)
  let E := pcEquivFlatKFlatOf R
  have hE : E.functor ⋙ (FlatKFlatOf R).ι = Pc.ι := rfl
  have iso1 : (qp ⋙ (P.ι ⋙ DerivedCategory.Qh)) ≅ Pc.ι ⋙ DerivedCategory.Q := by
    have h1 : qp ⋙ P.ι = Pc.ι ⋙ q := CategoryTheory.ObjectProperty.lift_comp_ι P (Pc.ι ⋙ q) (fun X => X.property)
    calc qp ⋙ (P.ι ⋙ DerivedCategory.Qh) ≅ (qp ⋙ P.ι) ⋙ DerivedCategory.Qh :=
          (Functor.associator _ _ _).symm
      _ ≅ (Pc.ι ⋙ q) ⋙ DerivedCategory.Qh := by rw [h1]
      _ ≅ Pc.ι ⋙ (q ⋙ DerivedCategory.Qh) := Functor.associator _ _ _
      _ ≅ Pc.ι ⋙ DerivedCategory.Q :=
          Functor.isoWhiskerLeft Pc.ι (DerivedCategory.quotientCompQhIso A)
  have iso2 : E.functor ⋙ ((FlatKFlatOf R).ι ⋙ DerivedCategory.Q) ≅ Pc.ι ⋙ DerivedCategory.Q := by
    calc E.functor ⋙ ((FlatKFlatOf R).ι ⋙ DerivedCategory.Q) ≅
          (E.functor ⋙ (FlatKFlatOf R).ι) ⋙ DerivedCategory.Q := (Functor.associator _ _ _).symm
      _ ≅ Pc.ι ⋙ DerivedCategory.Q := by rw [hE]
  have hm : W ≤ ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage
      (FlatKFlatOf R).ι).isoClosure.inverseImage E.functor := by
    intro X Y f hf
    exact MorphismProperty.le_isoClosure _ _ hf
  have hinv : ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage
      (FlatKFlatOf R).ι).IsInvertedBy ((FlatKFlatOf R).ι ⋙ DerivedCategory.Q) := by
    intro X Y f hf
    exact Localization.inverts DerivedCategory.Q _ _ hf
  exact Functor.IsLocalization.of_equivalence_source _ W _ _ E hm hinv (iso2.trans iso1.symm)

end GenericLocalization

end NativeZariskiLiftAssembly

end HodgeAtoms

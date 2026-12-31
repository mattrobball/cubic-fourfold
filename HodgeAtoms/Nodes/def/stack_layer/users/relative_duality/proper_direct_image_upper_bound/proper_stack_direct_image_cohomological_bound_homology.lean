module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.right_derived_functor_universal_property
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.CoheratorEquivalence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- The homotopy-level comparison for the unbounded total direct image: at a homotopy
category object represented by a complex `Y`, it is the cochain-level total right derived
unit at `Y`, transported along the quotient comparison isomorphisms. -/
noncomputable def unboundedTotalDirectImageComparison
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [hAdd : (Sheaf.moduleDirectImage φ).Additive] :
    ((Sheaf.moduleDirectImage φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) ⟶
      (DerivedCategory.Qh ⋙ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ) := by
  have hder := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.hasRightDerived_of_kInjectiveReplacement φ
    (fun K => _root_.unbounded_k_injective_replacement _ _ _ K)
  haveI := hder.choose_spec
  set Φ := Sheaf.moduleDirectImage φ with hΦdef
  set RF := ((Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))) with hRFdef
  have hRF : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ = RF := rfl
  rw [hRF]
  let β := ((Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
  exact
    { app := fun Y => (DerivedCategory.quotientCompQhIso _).hom.app _ ≫ β.app Y.as ≫
        RF.map ((DerivedCategory.quotientCompQhIso _).inv.app Y.as)
      naturality := by
        intro Y Z g
        obtain ⟨g₀, rfl⟩ :=
          (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective g
        have h1 := (DerivedCategory.quotientCompQhIso _).hom.naturality
          (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).map g₀)
        simp only [Functor.comp_map] at h1
        have h2 := β.naturality g₀
        simp only [Functor.comp_map] at h2
        have hinv := (DerivedCategory.quotientCompQhIso _).inv.naturality g₀
        simp only [Functor.comp_map] at hinv
        have h2' : ((((DerivedCategory.quotientCompQhIso _).hom.app (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).obj Y.as))) ≫
            DerivedCategory.Q.map (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).map g₀)) ≫ β.app Z.as =
            (DerivedCategory.quotientCompQhIso _).hom.app (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).obj Y.as) ≫ β.app Y.as ≫
              (DerivedCategory.Q ⋙ RF).map g₀ := by
          simp only [hRFdef, Category.assoc, h2, Functor.comp_map]
          rfl
        simp only [Functor.comp_obj, Functor.comp_map,
          Functor.mapHomotopyCategory_map, ← Category.assoc]
        rw [h1]
        have h3 : (((((DerivedCategory.quotientCompQhIso _).hom.app (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).obj Y.as))) ≫
              DerivedCategory.Q.map (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).map g₀)) ≫ β.app Z.as) ≫
            RF.map ((DerivedCategory.quotientCompQhIso _).inv.app Z.as) =
            (((DerivedCategory.quotientCompQhIso _).hom.app (((Φ.mapHomologicalComplex (ComplexShape.up ℤ))).obj Y.as)) ≫ β.app Y.as ≫
              (DerivedCategory.Q ⋙ RF).map g₀) ≫
            RF.map ((DerivedCategory.quotientCompQhIso _).inv.app Z.as) := congrArg (· ≫ _) h2'
        rw [h3]
        simp only [Category.assoc, ← Functor.map_comp, Functor.comp_map]
        rw [hinv] }

/-- The unbounded total direct image of a ringed-topos morphism is a right derived functor
of the module direct image on homotopy categories, with the comparison above. -/
theorem unboundedTotalDirectImage_isRightDerivedFunctor
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [hAdd : (Sheaf.moduleDirectImage φ).Additive] :
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).IsRightDerivedFunctor
      (unboundedTotalDirectImageComparison φ)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := by
  have hres : ∀ K : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ,
      ∃ (I : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ) (f : K ⟶ I),
        I.IsKInjective ∧ QuasiIso f := fun K => by
    obtain ⟨I, f, hf, hI⟩ := _root_.unbounded_k_injective_replacement _ _ _ K
    exact ⟨I, f, hI, hf⟩
  have hder := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.hasRightDerived_of_kInjectiveReplacement φ
    (fun K => _root_.unbounded_k_injective_replacement _ _ _ K)
  haveI := hder.choose_spec
  have huniv : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).IsRightDerivedFunctor
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.rightDerivedFunctorUniversalProperty φ
  have hβiso : ∀ (I : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ),
      I.IsKInjective → IsIso
        ((((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
            (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app I) := by
    have hiff := (Stacks.Injectives.KInjectiveResolution.isRightDerivedFunctor_iff_isIso_app_of_isKInjective
      (DerivedCategory.Q (C := SheafOfModules (ringCatSheaf S))) _ _
        (Stacks.DerivedQCoh.invertsQuasiIsoOfIsKInjective_mapHomologicalComplex _)).mp huniv
    exact fun I hI => hiff I hI
  apply Stacks.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective hres
  intro I hI
  have hβi : IsIso (((((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app I) := hβiso I hI
  have hHom : IsIso ((DerivedCategory.quotientCompQhIso _).hom.app (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    ⟨⟨(DerivedCategory.quotientCompQhIso _).inv.app _,
      (DerivedCategory.quotientCompQhIso _).hom_inv_id_app _,
      (DerivedCategory.quotientCompQhIso _).inv_hom_id_app _⟩⟩
  have hInv : IsIso ((DerivedCategory.quotientCompQhIso _).inv.app I) :=
    ⟨⟨(DerivedCategory.quotientCompQhIso _).hom.app _,
      (DerivedCategory.quotientCompQhIso _).inv_hom_id_app _,
      (DerivedCategory.quotientCompQhIso _).hom_inv_id_app _⟩⟩
  have hRFm : IsIso ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).map ((DerivedCategory.quotientCompQhIso _).inv.app I)) :=
    ⟨⟨(HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).map ((DerivedCategory.quotientCompQhIso _).hom.app I),
      by rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id],
      by rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]⟩⟩
  have hComp : IsIso (((((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app I ≫ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).map ((DerivedCategory.quotientCompQhIso _).inv.app I)) :=
    @IsIso.comp_isIso' _ _ _ _ _ _ _ hβi hRFm
  show IsIso ((DerivedCategory.quotientCompQhIso _).hom.app (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫ ((((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app I ≫ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).map ((DerivedCategory.quotientCompQhIso _).inv.app I))
  exact @IsIso.comp_isIso' _ _ _ _ _ _ _ hHom hComp

/-- The degree-`n` homology of the unbounded total direct image of a module placed in
degree zero is the classical `n`-th right derived functor of the module direct image. -/
theorem homologyUnboundedTotalDirectImageSingle
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [HasInjectiveResolutions (SheafOfModules (ringCatSheaf S))]
    (M : SheafOfModules (ringCatSheaf S)) (n : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor _ (n : ℤ)).obj
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      ((Sheaf.moduleDirectImage φ).rightDerived n).obj M) := by
  have hres : ∀ K : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ,
      ∃ (I : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ) (f : K ⟶ I),
        I.IsKInjective ∧ QuasiIso f := fun K => by
    obtain ⟨I, f, hf, hI⟩ := _root_.unbounded_k_injective_replacement _ _ _ K
    exact ⟨I, f, hI, hf⟩
  haveI := unboundedTotalDirectImage_isRightDerivedFunctor φ
  exact ⟨Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso _ _
    (unboundedTotalDirectImageComparison φ) hres M n⟩

end HodgeAtoms.Stack

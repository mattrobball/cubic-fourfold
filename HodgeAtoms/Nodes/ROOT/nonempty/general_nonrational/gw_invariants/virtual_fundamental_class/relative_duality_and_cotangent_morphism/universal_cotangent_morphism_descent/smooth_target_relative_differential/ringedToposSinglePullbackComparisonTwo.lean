module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Tactic.CategoryTheory.Slice

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

theorem HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {f f' : Sheaf.RingedToposMorphism R S}
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : Sheaf.RingedToposMorphism.Iso f f') (n : ℤ)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    {N : SheafOfModules.{w} (ringCatSheaf S)} (φ : (modulePullback R S f').obj M ⟶ N) :
    (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison e).hom.app
        ((DerivedCategory.singleFunctor _ n).obj M) ≫
      HodgeAtoms.Stack.ringedToposSinglePullbackComparison f' n M ≫
        (DerivedCategory.singleFunctor _ n).map φ =
    HodgeAtoms.Stack.ringedToposSinglePullbackComparison f n M ≫
      (DerivedCategory.singleFunctor _ n).map
        ((CategoryTheory.Sheaf.modulePullbackTwoIso e).hom.app M ≫ φ) := by
  have hcounit := totalPullbackTwoMorphismComparison_hom_app_counit e
    ((CochainComplex.singleFunctor _ n).obj M)
  have hnatTotal := (totalPullbackTwoMorphismComparison e).hom.naturality
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app
      ((CochainComplex.singleFunctor _ n).obj M))
  have hqnat := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} (ringCatSheaf S))).hom.naturality
    ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) (ComplexShape.up ℤ)).hom.app
      ((CochainComplex.singleFunctor _ n).obj M))
  simp only [Functor.comp_map] at hqnat
  have hTwoSingle :
      (NatIso.mapHomologicalComplex (modulePullbackTwoIso e) (ComplexShape.up ℤ)).hom.app
          ((CochainComplex.singleFunctor _ n).obj M) ≫
        (HomologicalComplex.singleMapHomologicalComplex (modulePullback R S f')
          (ComplexShape.up ℤ) n).hom.app M =
      (HomologicalComplex.singleMapHomologicalComplex (modulePullback R S f)
          (ComplexShape.up ℤ) n).hom.app M ≫
        (HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf S))
          (ComplexShape.up ℤ) n).map ((modulePullbackTwoIso e).hom.app M) := by
    have hns := HomologicalComplex.natTransMapHomologicalComplex_app_single_obj
      (τ := (modulePullbackTwoIso e).hom) (c := ComplexShape.up ℤ) n M
    have hcomp := congrArg
      (· ≫ (HomologicalComplex.singleMapHomologicalComplex (modulePullback R S f')
        (ComplexShape.up ℤ) n).hom.app M) hns
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hcomp
    exact hcomp
  have hαf :
      (ringedToposPullbackCochainComparison R S f).app
          ((CochainComplex.singleFunctor _ n).obj M) =
        (ringedToposTotalLeftPullback R S f).map
            ((DerivedCategory.quotientCompQhIso
              (SheafOfModules.{w} (ringCatSheaf R))).inv.app
              ((CochainComplex.singleFunctor _ n).obj M)) ≫
          (((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
              (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
                (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj
              ((CochainComplex.singleFunctor _ n).obj M)) ≫
          DerivedCategory.Qh.map
            (((modulePullback R S f).mapHomotopyCategoryFactors
              (ComplexShape.up ℤ)).hom.app
              ((CochainComplex.singleFunctor _ n).obj M)) ≫
          (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{w} (ringCatSheaf S))).hom.app
            (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((CochainComplex.singleFunctor _ n).obj M)) :=
    ringedToposPullbackCochainComparison_app R S f _
  have hαf' :
      (ringedToposPullbackCochainComparison R S f').app
          ((CochainComplex.singleFunctor _ n).obj M) =
        (ringedToposTotalLeftPullback R S f').map
            ((DerivedCategory.quotientCompQhIso
              (SheafOfModules.{w} (ringCatSheaf R))).inv.app
              ((CochainComplex.singleFunctor _ n).obj M)) ≫
          (((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
              (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
                (ComplexShape.up ℤ))).app
            ((HomotopyCategory.quotient _ _).obj
              ((CochainComplex.singleFunctor _ n).obj M)) ≫
          DerivedCategory.Qh.map
            (((modulePullback R S f').mapHomotopyCategoryFactors
              (ComplexShape.up ℤ)).hom.app
              ((CochainComplex.singleFunctor _ n).obj M)) ≫
          (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{w} (ringCatSheaf S))).hom.app
            (((modulePullback R S f').mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((CochainComplex.singleFunctor _ n).obj M)) :=
    ringedToposPullbackCochainComparison_app R S f' _
  simp only [HodgeAtoms.Stack.ringedToposSinglePullbackComparison,
    HodgeAtoms.derivedSingleCochainComparison,
    DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app, DerivedCategory.Q_obj_single_obj,
    Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  rw [hαf, hαf']
  simp only [ringedToposTotalLeftPullback,
    Functor.mapHomotopyCategoryFactors_hom_app, Functor.map_id,
    Category.comp_id, Category.id_comp, Category.assoc, Functor.map_comp]
  slice_rhs 6 8 => erw [Category.id_comp]
  slice_rhs 6 7 => rw [← DerivedCategory.Q_map_single_map, ← Functor.map_comp,
    ← hTwoSingle, Functor.map_comp]
  slice_rhs 5 6 => rw [← hqnat]
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  slice_rhs 3 4 => erw [CategoryTheory.Functor.map_id]
  slice_rhs 3 4 => erw [Category.comp_id]
  slice_rhs 3 4 => rw [← hcounit]
  slice_rhs 2 3 => erw [hnatTotal]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  simp only [Category.assoc, DerivedCategory.Q_obj_single_obj]
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  have hnat := (totalPullbackTwoMorphismComparison e).hom.naturality
    ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app M)
  simp only [DerivedCategory.singleFunctorIsoCompQ_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hnat
  rw [← hnat]
  rfl

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Tactic.CategoryTheory.Slice

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The single pullback comparison, expanded through the counit of the total
left derived pullback. The `quotientCompQhIso` factors are kept explicit: they
cannot be erased by `rfl` across the module boundary. -/
private theorem ringedToposSinglePullbackComparison_eq_counit_qc
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S)
    (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    letI : (Sheaf.modulePullback R S φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    letI : ((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
    ringedToposSinglePullbackComparison φ n M =
      (Sheaf.ringedToposTotalLeftPullback R S φ).map
          ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app M) ≫
        (Sheaf.ringedToposTotalLeftPullback R S φ).map
          ((DerivedCategory.quotientCompQhIso _).inv.app
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Qh.map
          (((Sheaf.modulePullback R S φ).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S φ)
            (ComplexShape.up ℤ) n).hom.app M) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ n).inv.app
          ((Sheaf.modulePullback R S φ).obj M) := by
  letI : (Sheaf.modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI : ((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  have hα : (Sheaf.ringedToposPullbackCochainComparison R S φ).app
        ((CochainComplex.singleFunctor _ n).obj M) =
      (Sheaf.ringedToposTotalLeftPullback R S φ).map
          ((DerivedCategory.quotientCompQhIso _).inv.app
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Qh.map
          (((Sheaf.modulePullback R S φ).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor _ n).obj M)) :=
    CategoryTheory.Sheaf.ringedToposPullbackCochainComparison_app R S φ _
  simp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison,
    Category.assoc]
  rw [hα]
  simp only [Category.assoc]

/-- Compatibility of the single identity pullback comparison with the total
identity comparison: comparing at a single complex and then mapping agrees with
mapping first and then comparing, up to the ordinary identity comparison. -/
theorem ringedToposSinglePullbackComparison_id
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [(Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R))
    {N : SheafOfModules.{w} (ringCatSheaf R)} (φ : M ⟶ N) :
    (Sheaf.totalPullbackIdentityComparison R).hom.app
        ((DerivedCategory.singleFunctor _ n).obj M) ≫
      (DerivedCategory.singleFunctor _ n).map φ =
    ringedToposSinglePullbackComparison (Sheaf.RingedToposMorphism.id R) n M ≫
      (DerivedCategory.singleFunctor _ n).map
        ((Sheaf.modulePullbackIdIso R).hom.app M ≫ φ) := by
  have hcmp_id : ringedToposSinglePullbackComparison (Sheaf.RingedToposMorphism.id R) n M =
      (Sheaf.ringedToposTotalLeftPullback R R (Sheaf.RingedToposMorphism.id R)).map
          ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app M) ≫
        (Sheaf.ringedToposTotalLeftPullback R R (Sheaf.RingedToposMorphism.id R)).map
          ((DerivedCategory.quotientCompQhIso _).inv.app
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Qh.map
          (((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex
            (Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R))
            (ComplexShape.up ℤ) n).hom.app M) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ n).inv.app
          ((Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R)).obj M) :=
    ringedToposSinglePullbackComparison_eq_counit_qc (Sheaf.RingedToposMorphism.id R) n M
  have hcounit := Sheaf.totalPullbackIdentityComparison_counit R
    ((CochainComplex.singleFunctor _ n).obj M)
  have hnatTotal := (Sheaf.totalPullbackIdentityComparison R).hom.naturality
    ((DerivedCategory.quotientCompQhIso _).inv.app ((CochainComplex.singleFunctor _ n).obj M))
  have hqnat := DerivedCategory.quotientCompQhIso_hom_naturality
    (C := SheafOfModules.{w} (ringCatSheaf R))
    ((NatIso.mapHomologicalComplex (Sheaf.modulePullbackIdIso R) (ComplexShape.up ℤ)).hom.app
        ((CochainComplex.singleFunctor _ n).obj M) ≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app
        ((CochainComplex.singleFunctor _ n).obj M))
  have hnatι := HomologicalComplex.natTransMapHomologicalComplex_app_single_obj
    (τ := (Sheaf.modulePullbackIdIso R).hom) (c := ComplexShape.up ℤ) n M
  have hιC : (NatIso.mapHomologicalComplex (Sheaf.modulePullbackIdIso R)
        (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor _ n).obj M) ≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom.app
        ((CochainComplex.singleFunctor _ n).obj M) =
    (HomologicalComplex.singleMapHomologicalComplex
        (Sheaf.modulePullback R R (Sheaf.RingedToposMorphism.id R))
        (ComplexShape.up ℤ) n).hom.app M ≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n).map
        ((Sheaf.modulePullbackIdIso R).hom.app M) := by
    have hcomp := congrArg
      (· ≫ (HomologicalComplex.singleMapHomologicalComplex
        (𝟭 (SheafOfModules.{w} (ringCatSheaf R))) (ComplexShape.up ℤ) n).hom.app M) hnatι
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hcomp
    rw [HomologicalComplex.singleMapHomologicalComplex_id_hom_app] at hcomp
    exact hcomp
  rw [hcmp_id]
  simp only [Functor.mapHomotopyCategoryFactors_hom_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  slice_rhs 5 8 => erw [DerivedCategory.singleFunctorIsoCompQ_inv_app, Category.id_comp,
    ← DerivedCategory.Q_map_single_map,
    CategoryTheory.Functor.map_comp (HomologicalComplex.single _ (ComplexShape.up ℤ) n)
      ((Sheaf.modulePullbackIdIso R).hom.app M) φ,
    ← CategoryTheory.Functor.map_comp, ← Category.assoc, ← hιC,
    CategoryTheory.Functor.map_comp]
  slice_rhs 5 6 => rw [← hqnat]
  slice_rhs 3 5 => erw [CategoryTheory.Functor.map_id, Category.id_comp, hcounit]
  slice_rhs 2 3 => erw [hnatTotal]
  simp only [Functor.id_map]
  slice_rhs 3 4 => erw [Iso.inv_hom_id_app]
  slice_rhs 2 3 => erw [Category.comp_id]
  rw [DerivedCategory.Q_map_single_map]
  have hnat := (Sheaf.totalPullbackIdentityComparison R).hom.naturality
    ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app M)
  simp only [CategoryTheory.Sheaf.ringedToposTotalLeftPullback] at hnat ⊢
  simp only [CategoryTheory.Functor.comp_obj] at hnat
  erw [← Category.assoc]
  erw [hnat]
  simp only [CategoryTheory.Functor.id_map, DerivedCategory.singleFunctorIsoCompQ_hom_app,
    Category.id_comp]
  rw [show (R.totalPullbackIdentityComparison.hom.app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M) ≫
          𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M)) =
        R.totalPullbackIdentityComparison.hom.app
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M)
      from Category.comp_id _]

/-- Compatibility of the single composition pullback comparison with the total
composition comparison: comparing along a composite and then mapping agrees with
comparing in stages, up to the ordinary composition comparison. -/
theorem ringedToposSinglePullbackComparison_comp
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R))
    {N' : SheafOfModules.{w} (ringCatSheaf T)}
    (ψ : ((Sheaf.modulePullback R S f) ⋙ (Sheaf.modulePullback S T g)).obj M ⟶ N') :
    ringedToposSinglePullbackComparison (Sheaf.RingedToposMorphism.comp f g) n M ≫
        (DerivedCategory.singleFunctor _ n).map
          ((Sheaf.modulePullbackCompIso f g).hom.app M ≫ ψ) =
      (Sheaf.totalPullbackCompositionComparison f g).hom.app
          ((DerivedCategory.singleFunctor _ n).obj M) ≫
        (Sheaf.ringedToposTotalLeftPullback S T g).map
          (ringedToposSinglePullbackComparison f n M) ≫
        ringedToposSinglePullbackComparison g n ((Sheaf.modulePullback R S f).obj M) ≫
        (DerivedCategory.singleFunctor _ n).map ψ := by
  have hcmp_f : ringedToposSinglePullbackComparison f n M =
      (Sheaf.ringedToposTotalLeftPullback R S f).map
          ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app M) ≫
        (Sheaf.ringedToposTotalLeftPullback R S f).map
          ((DerivedCategory.quotientCompQhIso _).inv.app
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Qh.map
          (((Sheaf.modulePullback R S f).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S f)
            (ComplexShape.up ℤ) n).hom.app M) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ n).inv.app
          ((Sheaf.modulePullback R S f).obj M) :=
    ringedToposSinglePullbackComparison_eq_counit_qc f n M
  have hcmp_g : ringedToposSinglePullbackComparison g n ((Sheaf.modulePullback R S f).obj M) =
      (Sheaf.ringedToposTotalLeftPullback S T g).map
          ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app
            ((Sheaf.modulePullback R S f).obj M)) ≫
        (Sheaf.ringedToposTotalLeftPullback S T g).map
          ((DerivedCategory.quotientCompQhIso _).inv.app
            ((CochainComplex.singleFunctor _ n).obj ((Sheaf.modulePullback R S f).obj M))) ≫
        (Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj
            ((CochainComplex.singleFunctor _ n).obj ((Sheaf.modulePullback R S f).obj M))) ≫
        DerivedCategory.Qh.map
          (((Sheaf.modulePullback S T g).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app
            ((CochainComplex.singleFunctor _ n).obj ((Sheaf.modulePullback R S f).obj M))) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((Sheaf.modulePullback S T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor _ n).obj ((Sheaf.modulePullback R S f).obj M))) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback S T g)
            (ComplexShape.up ℤ) n).hom.app ((Sheaf.modulePullback R S f).obj M)) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ n).inv.app
          ((Sheaf.modulePullback S T g).obj ((Sheaf.modulePullback R S f).obj M)) :=
    ringedToposSinglePullbackComparison_eq_counit_qc g n ((Sheaf.modulePullback R S f).obj M)
  have hcmp_comp : ringedToposSinglePullbackComparison
        (Sheaf.RingedToposMorphism.comp f g) n M =
      (Sheaf.ringedToposTotalLeftPullback R T (Sheaf.RingedToposMorphism.comp f g)).map
          ((DerivedCategory.singleFunctorIsoCompQ _ n).hom.app M) ≫
        (Sheaf.ringedToposTotalLeftPullback R T (Sheaf.RingedToposMorphism.comp f g)).map
          ((DerivedCategory.quotientCompQhIso _).inv.app
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Qh.map
          (((Sheaf.modulePullback R T
              (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor _ n).obj M)) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((Sheaf.modulePullback R T
              (Sheaf.RingedToposMorphism.comp f g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor _ n).obj M)) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex
            (Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g))
            (ComplexShape.up ℤ) n).hom.app M) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ n).inv.app
          ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).obj M) :=
    ringedToposSinglePullbackComparison_eq_counit_qc (Sheaf.RingedToposMorphism.comp f g) n M
  have hcounit' : (Sheaf.totalPullbackCompositionComparison f g).hom.app
        (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M))) ≫
      (Sheaf.ringedToposTotalLeftPullback S T g).map
        ((Functor.totalLeftDerivedCounit
            ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh)
            DerivedCategory.Qh
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M))) ≫
      (Functor.totalLeftDerivedCounit
          ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh)
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
        ((HomotopyCategory.quotient _ _).obj
          (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor _ n).obj M))) =
    (Functor.totalLeftDerivedCounit
        ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
      ((HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ n).obj M)) ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          ((Functor.mapHomologicalComplexCompIso
            (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app
            ((CochainComplex.singleFunctor _ n).obj M))) :=
    Sheaf.totalPullbackCompositionComparison_counit f g
      ((CochainComplex.singleFunctor _ n).obj M)
  have hτC0 : (Functor.mapHomologicalComplexCompIso
        (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app
        ((CochainComplex.singleFunctor _ n).obj M) =
      ((Sheaf.modulePullbackCompIso f g).hom.mapHomologicalComplex
        (ComplexShape.up ℤ)).app ((CochainComplex.singleFunctor _ n).obj M) := rfl
  have hnatτ := HomologicalComplex.natTransMapHomologicalComplex_app_single_obj
    (τ := (Sheaf.modulePullbackCompIso f g).hom) (c := ComplexShape.up ℤ) n M
  have hFGinv := HomologicalComplex.singleMapHomologicalComplex_comp_inv_app
    (F := Sheaf.modulePullback R S f) (F' := Sheaf.modulePullback S T g)
    (c := ComplexShape.up ℤ) n M
  have hτC : (Functor.mapHomologicalComplexCompIso
        (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app
        ((CochainComplex.singleFunctor _ n).obj M) ≫
      ((Sheaf.modulePullback S T g).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S f)
          (ComplexShape.up ℤ) n).hom.app M) ≫
      (HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback S T g)
        (ComplexShape.up ℤ) n).hom.app ((Sheaf.modulePullback R S f).obj M) ≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n).map ψ =
    (HomologicalComplex.singleMapHomologicalComplex
        (Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g))
        (ComplexShape.up ℤ) n).hom.app M ≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n).map
        ((Sheaf.modulePullbackCompIso f g).hom.app M) ≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n).map ψ := by
    rw [hτC0, hnatτ, hFGinv]
    slice_lhs 4 5 => erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    slice_lhs 3 5 => erw [Category.id_comp, Iso.inv_hom_id_app]
    erw [Category.id_comp]
  have hεg := (Functor.totalLeftDerivedCounit
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).naturality
    ((HomotopyCategory.quotient _ _).map
      ((HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S f)
        (ComplexShape.up ℤ) n).hom.app M))
  simp only [Functor.comp_map, Functor.mapHomotopyCategory_map] at hεg
  have hcompNat := (Sheaf.totalPullbackCompositionComparison f g).hom.naturality
    ((DerivedCategory.quotientCompQhIso _).inv.app ((CochainComplex.singleFunctor _ n).obj M))
  rw [hcmp_comp]
  slice_rhs 2 2 => rw [hcmp_f]
  slice_rhs 3 3 => rw [hcmp_g]
  simp only [CategoryTheory.Functor.map_comp, Functor.mapHomotopyCategoryFactors_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  simp only [CategoryTheory.Functor.comp_obj]
  slice_rhs 14 16 => erw [DerivedCategory.singleFunctorIsoCompQ_inv_app, Category.id_comp,
    ← DerivedCategory.Q_map_single_map, ← CategoryTheory.Functor.map_comp]
  slice_rhs 7 10 => erw [DerivedCategory.singleFunctorIsoCompQ_inv_app,
    CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp,
    ← CategoryTheory.Functor.map_comp]
  slice_rhs 7 7 => rw [DerivedCategory.quotientCompQhIso_inv_naturality]
  slice_rhs 7 7 => rw [CategoryTheory.Functor.map_comp]
  slice_rhs 8 9 => erw [hεg]
  slice_rhs 9 11 => erw [CategoryTheory.Functor.map_id, Category.id_comp,
    DerivedCategory.quotientCompQhIso_hom_naturality]
  slice_rhs 10 11 => rw [← CategoryTheory.Functor.map_comp]
  slice_rhs 6 8 => erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  -- Terminal comparison chase (see board #112247 and #112669).
  simp only [CategoryTheory.Functor.comp_map] at hcompNat
  simp only [Sheaf.ringedToposTotalLeftPullback]
  simp only [Sheaf.ringedToposTotalLeftPullback] at hcounit'
  rw [DerivedCategory.singleFunctorIsoCompQ_hom_app]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  have hcompNat' : (Sheaf.totalPullbackCompositionComparison f g).hom.app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M) ≫
      ((((S.modulePullback T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalLeftDerived
          DerivedCategory.Qh (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))).map
        ((((R.modulePullback S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).totalLeftDerived
            DerivedCategory.Qh (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).map
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app
            ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M)))) =
    ((((R.modulePullback T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
        DerivedCategory.Qh (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).map
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app
        ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M))) ≫
    (Sheaf.totalPullbackCompositionComparison f g).hom.app
      (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M))) :=
    hcompNat.symm
  have hnatv'' : DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso
            (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app
            ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M))) ≫
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.app
        (((Sheaf.modulePullback S T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) n ⋙
            (Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) =
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.app
        (((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M)) ≫
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso
          (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app
          ((CochainComplex.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj M)) :=
    DerivedCategory.quotientCompQhIso_hom_naturality _
  simp only [← Category.assoc]
  slice_rhs 1 3 => rw [hcompNat']
  slice_rhs 2 5 => erw [hcounit']
  slice_rhs 3 5 => rw [hnatv'']
  slice_rhs 4 6 => rw [← CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [hτC]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rw [DerivedCategory.Q_map_single_map, DerivedCategory.Q_map_single_map]

end HodgeAtoms.Stack

end

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import TauCeti.Algebra.Homology.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D B : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} B]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]

/-- The cochain comparison is the derived counit between the two quotient comparisons. -/
private theorem cochainComparison_eq_counit (f : RingedToposMorphism R S)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    (ringedToposPullbackCochainComparison R S f).app X =
      (ringedToposTotalLeftPullback R S f).map
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app X) ≫
        (((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
            (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj X) ≫
        (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) := by
  refine (ringedToposPullbackCochainComparison_app R S f X).trans ?_
  congr 2
  change DerivedCategory.Qh.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- On a cochain complex, the composition comparison of the total derived pullbacks commutes with
the cochain comparisons and the composition comparison of the module pullbacks. -/
theorem ringedToposCochainComparison_comp
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback S T g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
    letI : (modulePullback R T (RingedToposMorphism.comp f g)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp f g)).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S T g).choose_spec.2
    letI : ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp f g)).choose_spec.2
    (totalPullbackCompositionComparison f g).hom.app (DerivedCategory.Q.obj X) ≫
        (ringedToposTotalLeftPullback S T g).map
          ((ringedToposPullbackCochainComparison R S f).app X) ≫
        (ringedToposPullbackCochainComparison S T g).app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (ringedToposPullbackCochainComparison R T (RingedToposMorphism.comp f g)).app X ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (modulePullbackCompIso f g) (ComplexShape.up ℤ)).hom.app
            X) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback S T g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  letI : (modulePullback R T (RingedToposMorphism.comp f g)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R T (RingedToposMorphism.comp f g)).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S T g).choose_spec.2
  letI : ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R T
      (RingedToposMorphism.comp f g)).choose_spec.2
  rw [cochainComparison_eq_counit f X, cochainComparison_eq_counit g,
    cochainComparison_eq_counit (RingedToposMorphism.comp f g) X]
  have hn := (totalPullbackCompositionComparison f g).hom.naturality
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app X)
  have h := totalPullbackCompositionComparison_counit f g X
  have hq := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.naturality
    ((NatIso.mapHomologicalComplex (modulePullbackCompIso f g) (ComplexShape.up ℤ)).hom.app X)
  have hcancel : ∀ {A : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
      (u : A ⟶ DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj
        (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X))),
      (u ≫ (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
        (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).inv.app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) = u := by
    intro A u
    rw [Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id u
  refine (congrArg (fun m => (totalPullbackCompositionComparison f g).hom.app
      (DerivedCategory.Q.obj X) ≫ m)
    (show (ringedToposTotalLeftPullback S T g).map
          ((ringedToposTotalLeftPullback R S f).map
              ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app
                X) ≫
            (((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
              (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
                (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj X) ≫
            (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          (ringedToposTotalLeftPullback S T g).map
            ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).inv.app
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          (((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
            (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
              (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.app
            (((modulePullback S T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) =
        (ringedToposTotalLeftPullback S T g).map
            ((ringedToposTotalLeftPullback R S f).map
              ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app
                X)) ≫
          (ringedToposTotalLeftPullback S T g).map
            ((((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
              DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
              (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
                (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj X)) ≫
          (((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
            (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
              (ComplexShape.up ℤ))).app ((HomotopyCategory.quotient _ _).obj
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf T))).hom.app
            (((modulePullback S T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) by
      rw [← Category.assoc, ← Functor.map_comp]
      refine (congrArg (fun m => (ringedToposTotalLeftPullback S T g).map m ≫ _)
        ((congrArg (fun m => m ≫ _) (Category.assoc _ _ _).symm).trans (hcancel _))).trans ?_
      exact (congrArg (fun m => m ≫ _)
        ((ringedToposTotalLeftPullback S T g).map_comp _ _)).trans (Category.assoc _ _ _))).trans ?_
  refine (reassoc_of% hn.symm) _ |>.trans ?_
  refine (congrArg (fun m => _ ≫ m) ((reassoc_of% h) _)).trans ?_
  refine (congrArg (fun m => _ ≫ _ ≫ m) hq).trans ?_
  refine Eq.symm ((Category.assoc _ _ _).trans ?_)
  exact congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)

/-- On a cochain complex, the comparison of the total derived pullbacks along an invertible
2-morphism commutes with the cochain comparisons. -/
theorem ringedToposCochainComparison_twoIso
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f')
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback R S f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f').choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f').choose_spec.2
    (totalPullbackTwoMorphismComparison a).hom.app (DerivedCategory.Q.obj X) ≫
        (ringedToposPullbackCochainComparison R S f').app X =
      (ringedToposPullbackCochainComparison R S f).app X ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (modulePullbackTwoIso (R := R) (S := S) (f := f) (f' := f') a) (ComplexShape.up ℤ)).hom.app
            X) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R S f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f').choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : ((modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f').choose_spec.2
  rw [cochainComparison_eq_counit f X, cochainComparison_eq_counit f' X]
  have hn := (totalPullbackTwoMorphismComparison a).hom.naturality
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R))).inv.app X)
  have h := totalPullbackTwoMorphismComparison_hom_app_counit a X
  have hq := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S))).hom.naturality
    ((NatIso.mapHomologicalComplex (modulePullbackTwoIso (R := R) (S := S) (f := f) (f' := f') a)
      (ComplexShape.up ℤ)).hom.app X)
  refine (reassoc_of% hn.symm) _ |>.trans ?_
  refine (congrArg (fun m => _ ≫ m) ((reassoc_of% h) _)).trans ?_
  refine (congrArg (fun m => _ ≫ _ ≫ m) hq).trans ?_
  refine Eq.symm ((Category.assoc _ _ _).trans ?_)
  exact congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)

/-- The unit of the unbounded total direct image on complexes: it is compatible with the counits
of the two adjunctions and is invertible on K-injective complexes. -/
theorem exists_directImageCochainUnit (φ : RingedToposMorphism R S) :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    ∀ [(moduleDirectImage φ).Additive],
    ∃ rho : (moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
        DerivedCategory.Q ⋙ unboundedTotalDirectImage φ,
      (∀ I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ,
        (ringedToposTotalLeftPullback R S φ).map (rho.app I) ≫
            (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.counit.app
              (DerivedCategory.Q.obj I) =
          (ringedToposPullbackCochainComparison R S φ).app
              (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
            DerivedCategory.Q.map
              (((modulePullbackDirectImageAdjunction R S φ).mapHomologicalComplex
                (ComplexShape.up ℤ)).counit.app I)) ∧
      ∀ I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ, I.IsKInjective →
        IsIso (rho.app I) := by
  intro _
  letI : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI := (hasRightDerived_of_kInjectiveReplacement φ
    (fun X => _root_.unbounded_k_injective_replacement _ _ _ X)).choose_spec
  let rho : (moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ unboundedTotalDirectImage φ :=
    ((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  let adj := (derivedPullbackDirectImageAdjunction R S φ).derivedAdj
  let ca := (modulePullbackDirectImageAdjunction R S φ).mapHomologicalComplex (ComplexShape.up ℤ)
  have hK : ∀ I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ, I.IsKInjective →
      IsIso (rho.app I) ∧
        (ringedToposTotalLeftPullback R S φ).map (rho.app I) ≫
            adj.counit.app (DerivedCategory.Q.obj I) =
          (ringedToposPullbackCochainComparison R S φ).app
              (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
            DerivedCategory.Q.map (ca.counit.app I) := by
    intro I hI
    haveI := hI
    have h := (derivedPullbackDirectImageAdjunction R S φ).derivedFromOrdinary
    obtain ⟨-, h2, -⟩ := h
    obtain ⟨hRu, eps, heps, hcounit⟩ := h2 I I (𝟙 I) inferInstance hI
    refine ⟨hRu, ?_⟩
    haveI : IsIso (rho.app I) := hRu
    have he : eps = ca.counit.app I := by
      apply HomologicalComplex.hom_ext
      intro n
      rw [heps n]
      exact (Adjunction.mapHomologicalComplex_counit_app_f
        (modulePullbackDirectImageAdjunction R S φ) (ComplexShape.up ℤ) I n).symm
    change (ringedToposTotalLeftPullback R S φ).map (rho.app I) ≫
      (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.counit.app
        (DerivedCategory.Q.obj I) = _
    rw [hcounit, he]
    simp only [CategoryTheory.Functor.map_id, IsIso.inv_id, Category.id_comp, Category.comp_id]
    rw [← Functor.map_comp_assoc]
    change (ringedToposTotalLeftPullback R S φ).map (rho.app I ≫ inv (rho.app I)) ≫ _ = _
    rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨rho, fun I => ?_, fun I hI => (hK I hI).1⟩
  obtain ⟨M, r, hr, hM⟩ := _root_.unbounded_k_injective_replacement _ _ _ I
  haveI := hr
  rw [← cancel_mono (DerivedCategory.Q.map r), Category.assoc, Category.assoc]
  have e1 := adj.counit.naturality (DerivedCategory.Q.map r)
  have e2 := rho.naturality r
  have e3 := (ringedToposPullbackCochainComparison R S φ).naturality
    (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).map r)
  have e4 := ca.counit.naturality r
  simp only [Functor.comp_map, Functor.id_map] at e1 e2 e3 e4
  calc (ringedToposTotalLeftPullback R S φ).map (rho.app I) ≫
          adj.counit.app (DerivedCategory.Q.obj I) ≫ DerivedCategory.Q.map r
      = (ringedToposTotalLeftPullback R S φ).map
            (rho.app I ≫ (unboundedTotalDirectImage φ).map (DerivedCategory.Q.map r)) ≫
          adj.counit.app (DerivedCategory.Q.obj M) := by
        rw [Functor.map_comp, Category.assoc, e1]
    _ = (ringedToposTotalLeftPullback R S φ).map
            (DerivedCategory.Q.map
              (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).map r) ≫
              rho.app M) ≫
          adj.counit.app (DerivedCategory.Q.obj M) := by rw [e2]
    _ = (ringedToposTotalLeftPullback R S φ).map
            (DerivedCategory.Q.map
              (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).map r)) ≫
          (ringedToposPullbackCochainComparison R S φ).app
              (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
            DerivedCategory.Q.map (ca.counit.app M) := by
        rw [Functor.map_comp, Category.assoc, (hK M hM).2]
    _ = (ringedToposPullbackCochainComparison R S φ).app
            (((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          DerivedCategory.Q.map (ca.counit.app I) ≫ DerivedCategory.Q.map r := by
        rw [reassoc_of% e3, ← Functor.map_comp, ← Functor.map_comp, e4]

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {C D B E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} B]
  [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {M : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {T : Sheaf H CommRingCat.{w}} {U : Sheaf M CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]

/-- The comparison of the module pullbacks along the two sides of a square of ringed-topos
morphisms which commutes up to the invertible 2-morphisms shown. -/
noncomputable def modulePullbackSquareIso
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq) :
    modulePullback R T a ⋙ modulePullback T U q ≅
      modulePullback R S f ⋙ modulePullback S U p :=
  (modulePullbackTwoIso.{w} c₁ ≪≫ modulePullbackCompIso.{w} a q).symm ≪≫
    (modulePullbackTwoIso.{w} d).symm ≪≫ (modulePullbackTwoIso.{w} c₂ ≪≫ modulePullbackCompIso.{w} f p)

/-- The comparison of the total derived pullbacks along the two sides of such a square. -/
noncomputable def totalPullbackSquareIso
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq) :
    ringedToposTotalLeftPullback R T a ⋙ ringedToposTotalLeftPullback T U q ≅
      ringedToposTotalLeftPullback R S f ⋙ ringedToposTotalLeftPullback S U p :=
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : (modulePullback S U p).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S U p).choose
  letI : ((modulePullback S U p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S U p).choose_spec.2
  letI : (modulePullback R T a).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R T a).choose
  letI : ((modulePullback R T a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R T a).choose_spec.2
  letI : (modulePullback T U q).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
  letI : ((modulePullback T U q).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose_spec.2
  letI : (modulePullback R U aq).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose
  letI : ((modulePullback R U aq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose_spec.2
  letI : (modulePullback R U fp).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
  letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
  letI : (modulePullback R U (RingedToposMorphism.comp a q)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose
  letI : ((modulePullback R U (RingedToposMorphism.comp a q)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose_spec.2
  letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
  letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
  (totalPullbackTwoMorphismComparison.{w} c₁ ≪≫ totalPullbackCompositionComparison.{w} a q).symm ≪≫
    (totalPullbackTwoMorphismComparison.{w} d).symm ≪≫
    (totalPullbackTwoMorphismComparison.{w} c₂ ≪≫ totalPullbackCompositionComparison.{w} f p)

/-- The formula for the comparison of module pullbacks around a square. -/
theorem modulePullbackSquareIso_eq
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq) :
    modulePullbackSquareIso f p a q c₁ c₂ d =
      (modulePullbackTwoIso.{w} c₁ ≪≫ modulePullbackCompIso.{w} a q).symm ≪≫
        (modulePullbackTwoIso.{w} d).symm ≪≫
        (modulePullbackTwoIso.{w} c₂ ≪≫ modulePullbackCompIso.{w} f p) := by
  rw [modulePullbackSquareIso]

/-- The formula for the comparison of total derived pullbacks around a square. -/
theorem totalPullbackSquareIso_eq
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : (modulePullback S U p).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S U p).choose
    letI : ((modulePullback S U p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S U p).choose_spec.2
    letI : (modulePullback R T a).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R T a).choose
    letI : ((modulePullback R T a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T a).choose_spec.2
    letI : (modulePullback T U q).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
    letI : ((modulePullback T U q).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso T U q).choose_spec.2
    letI : (modulePullback R U aq).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose
    letI : ((modulePullback R U aq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose_spec.2
    letI : (modulePullback R U fp).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
    letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
    letI : (modulePullback R U (RingedToposMorphism.comp a q)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose
    letI : ((modulePullback R U (RingedToposMorphism.comp a q)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose_spec.2
    letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
    letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
    totalPullbackSquareIso f p a q c₁ c₂ d =
      (totalPullbackTwoMorphismComparison.{w} c₁ ≪≫
          totalPullbackCompositionComparison.{w} a q).symm ≪≫
        (totalPullbackTwoMorphismComparison.{w} d).symm ≪≫
        (totalPullbackTwoMorphismComparison.{w} c₂ ≪≫
          totalPullbackCompositionComparison.{w} f p) := by
  unfold totalPullbackSquareIso
  rfl

/-- One side of the square: a 2-morphism followed by a composition, on a cochain complex. -/
private theorem cochainComparison_side
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    {fp : RingedToposMorphism R U}
    (c : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : (modulePullback S U p).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S U p).choose
    letI : ((modulePullback S U p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S U p).choose_spec.2
    letI : (modulePullback R U fp).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
    letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
    letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
    letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
    (totalPullbackTwoMorphismComparison.{w} c ≪≫ totalPullbackCompositionComparison.{w} f p).hom.app
          (DerivedCategory.Q.obj X) ≫
        (ringedToposTotalLeftPullback S U p).map
          ((ringedToposPullbackCochainComparison R S f).app X) ≫
        (ringedToposPullbackCochainComparison S U p).app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (ringedToposPullbackCochainComparison R U fp).app X ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (modulePullbackTwoIso.{w} c ≪≫ modulePullbackCompIso.{w} f p).hom (ComplexShape.up ℤ)).app X) := by
  letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
  letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : (modulePullback S U p).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S U p).choose
  letI : ((modulePullback S U p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S U p).choose_spec.2
  letI : (modulePullback R U fp).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
  letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
  letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
  letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
  have h1 := ringedToposCochainComparison_comp f p X
  have h2 := ringedToposCochainComparison_twoIso c X
  rw [Iso.trans_hom, NatTrans.comp_app]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (CategoryStruct.comp _) h1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ _) h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (CategoryStruct.comp _) ?_
  exact (DerivedCategory.Q.map_comp _ _).symm

/-- On a cochain complex, the comparison of the total derived pullbacks around a square commutes
with the cochain comparisons and the comparison of the module pullbacks. -/
theorem totalPullbackSquareIso_cochain
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : (modulePullback S U p).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S U p).choose
    letI : ((modulePullback S U p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S U p).choose_spec.2
    letI : (modulePullback R T a).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R T a).choose
    letI : ((modulePullback R T a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T a).choose_spec.2
    letI : (modulePullback T U q).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
    letI : ((modulePullback T U q).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso T U q).choose_spec.2
    letI : (modulePullback R U (RingedToposMorphism.comp a q)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose
    letI : ((modulePullback R U (RingedToposMorphism.comp a q)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose_spec.2
    letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
    letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
    letI : (modulePullback R U aq).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose
    letI : ((modulePullback R U aq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose_spec.2
    letI : (modulePullback R U fp).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
    letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
    (totalPullbackSquareIso f p a q c₁ c₂ d).hom.app (DerivedCategory.Q.obj X) ≫
        (ringedToposTotalLeftPullback S U p).map
          ((ringedToposPullbackCochainComparison R S f).app X) ≫
        (ringedToposPullbackCochainComparison S U p).app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (ringedToposTotalLeftPullback T U q).map
          ((ringedToposPullbackCochainComparison R T a).app X) ≫
        (ringedToposPullbackCochainComparison T U q).app
          (((modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (modulePullbackSquareIso f p a q c₁ c₂ d).hom (ComplexShape.up ℤ)).app X) := by
  letI : (modulePullback R U (RingedToposMorphism.comp a q)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose
  letI : ((modulePullback R U (RingedToposMorphism.comp a q)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp a q)).choose_spec.2
  letI : (modulePullback R U (RingedToposMorphism.comp f p)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose
  letI : ((modulePullback R U (RingedToposMorphism.comp f p)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U (RingedToposMorphism.comp f p)).choose_spec.2
  letI : (modulePullback R U aq).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose
  letI : ((modulePullback R U aq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose_spec.2
  letI : (modulePullback R U fp).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
  letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI : (modulePullback S U p).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S U p).choose
  letI : ((modulePullback S U p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S U p).choose_spec.2
  letI : (modulePullback R T a).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R T a).choose
  letI : ((modulePullback R T a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R T a).choose_spec.2
  letI : (modulePullback T U q).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
  letI : ((modulePullback T U q).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose_spec.2
  letI : (modulePullback R U aq).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose
  letI : ((modulePullback R U aq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U aq).choose_spec.2
  letI : (modulePullback R U fp).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose
  letI : ((modulePullback R U fp).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R U fp).choose_spec.2
  have h1 := cochainComparison_side a q c₁ X
  have h2 := cochainComparison_side f p c₂ X
  have h3 := ringedToposCochainComparison_twoIso d X
  set G₁ := totalPullbackTwoMorphismComparison.{w} c₁ ≪≫ totalPullbackCompositionComparison.{w} a q
    with hG₁
  set G₂ := totalPullbackTwoMorphismComparison.{w} c₂ ≪≫ totalPullbackCompositionComparison.{w} f p
    with hG₂
  set P₁ := modulePullbackTwoIso.{w} c₁ ≪≫ modulePullbackCompIso.{w} a q with hP₁
  set P₂ := modulePullbackTwoIso.{w} c₂ ≪≫ modulePullbackCompIso.{w} f p with hP₂
  let m₁ := (NatIso.mapHomologicalComplex P₁ (ComplexShape.up ℤ)).app X
  let md := (NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} d) (ComplexShape.up ℤ)).app X
  let m₂ := (NatIso.mapHomologicalComplex P₂ (ComplexShape.up ℤ)).app X
  have hs : (NatTrans.mapHomologicalComplex (modulePullbackSquareIso f p a q c₁ c₂ d).hom
      (ComplexShape.up ℤ)).app X = m₁.inv ≫ md.inv ≫ m₂.hom := by
    ext n
    simp [modulePullbackSquareIso, m₁, md, m₂, hP₁, hP₂]
  have e1 : G₁.inv.app (DerivedCategory.Q.obj X) ≫
      (ringedToposPullbackCochainComparison R U aq).app X =
        ((ringedToposTotalLeftPullback T U q).map
            ((ringedToposPullbackCochainComparison R T a).app X) ≫
          (ringedToposPullbackCochainComparison T U q).app
            (((modulePullback R T a).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          DerivedCategory.Q.map m₁.inv := by
    refine (Iso.eq_comp_inv (DerivedCategory.Q.mapIso m₁)).mpr ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (CategoryStruct.comp _) h1.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ _) (Iso.inv_hom_id_app G₁ _)).trans (Category.id_comp _))
  have e3 : (totalPullbackTwoMorphismComparison.{w} d).inv.app (DerivedCategory.Q.obj X) ≫
      (ringedToposPullbackCochainComparison R U fp).app X =
        (ringedToposPullbackCochainComparison R U aq).app X ≫ DerivedCategory.Q.map md.inv := by
    refine (Iso.eq_comp_inv (DerivedCategory.Q.mapIso md)).mpr ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (CategoryStruct.comp _) h3.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ _)
        (Iso.inv_hom_id_app (totalPullbackTwoMorphismComparison.{w} d) _)).trans
        (Category.id_comp _))
  rw [hs]
  change (G₁.inv.app (DerivedCategory.Q.obj X) ≫
      (totalPullbackTwoMorphismComparison.{w} d).inv.app (DerivedCategory.Q.obj X) ≫
      G₂.hom.app (DerivedCategory.Q.obj X)) ≫ _ = _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun m => _ ≫ _ ≫ m) h2).trans ?_
  refine (congrArg (CategoryStruct.comp _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun m => m ≫ _) e3).trans (Category.assoc _ _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ _) e1).trans ?_
  have glue : ∀ {A B : DerivedCategory (SheafOfModules.{w} (ringCatSheaf U))}
      {C₁ C₂ C₃ C₄ : CochainComplex (SheafOfModules.{w} (ringCatSheaf U)) ℤ}
      (x : A ⟶ B) (y : B ⟶ DerivedCategory.Q.obj C₁) (k : C₁ ⟶ C₂) (l : C₂ ⟶ C₃)
      (m : C₃ ⟶ C₄),
      ((x ≫ y) ≫ DerivedCategory.Q.map k) ≫ DerivedCategory.Q.map l ≫ DerivedCategory.Q.map m =
        x ≫ y ≫ DerivedCategory.Q.map (k ≫ l ≫ m) := by
    intro A B C₁ C₂ C₃ C₄ x y k l m
    simp only [Category.assoc, Functor.map_comp]
  exact glue _ _ _ _ _

end CategoryTheory.Sheaf

namespace HodgeAtoms

/-- The mate of a comparison of left adjoints, taken degreewise on complexes, is invertible when
the mate on objects is. -/
theorem isIso_mateEquiv_app_mapHomologicalComplex
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B']
    {P : B ⥤ A} {F : A ⥤ B} {P' : B' ⥤ A'} {F' : A' ⥤ B'} {E : A ⥤ A'} {E' : B ⥤ B'}
    [P.Additive] [F.Additive] [P'.Additive] [F'.Additive] [E.Additive] [E'.Additive]
    (adj : P ⊣ F) (adj' : P' ⊣ F') (s : E' ⋙ P' ⟶ P ⋙ E) (hs : IsIso (mateEquiv adj adj' s).natTrans)
    {ι : Type*} (c : ComplexShape ι) (I : HomologicalComplex A c) :
    IsIso ((mateEquiv (adj.mapHomologicalComplex c) (adj'.mapHomologicalComplex c)
      (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
          P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
        NatTrans.mapHomologicalComplex s c)).app I) := by
  haveI := hs
  have h : ∀ n, ((mateEquiv (adj.mapHomologicalComplex c) (adj'.mapHomologicalComplex c)
      (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
          P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
        NatTrans.mapHomologicalComplex s c)).app I).f n =
      (mateEquiv adj adj' s).natTrans.app (I.X n) := by
    intro n
    simp [mateEquiv_apply]
  haveI : ∀ n, IsIso (((mateEquiv (adj.mapHomologicalComplex c) (adj'.mapHomologicalComplex c)
      (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
          P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
        NatTrans.mapHomologicalComplex s c)).app I).f n) := fun n => by
    rw [h n]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

end HodgeAtoms

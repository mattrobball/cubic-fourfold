module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.mate_isomorphism_under_equivalence_square
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import Mathlib.CategoryTheory.Sites.LeftExact
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- An atlas equivalence transports a shifted finite locally free module, and the right
mate of the induced derived triangle comparison is an isomorphism. -/
theorem dmAtlasSchemeProjectionDerivedComparison_of_isFiniteLocallyFree
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (T : SmoothAtlas S.toSchPseudofunctor)
    (H : SheafOfModules.{u + 1} (Oet X))
    (hH : SheafOfModules.isFiniteLocallyFree (Oet X) H)
    (m : ℤ)
    (U : Scheme.{u})
    (e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
      (twoFibreProductStack f T.map).toSchPseudofunctor)
    (k : U ⟶ T.U)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U).toSchPseudofunctor)
      (G := (schemeStack T.U).toSchPseudofunctor))
      (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map)) (schemeStackMap k))
    (hP : IsDeligneMumford (twoFibreProductStack f T.map)) :
    let hT : IsDeligneMumford (schemeStack T.U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
    let hU : IsDeligneMumford (schemeStack U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let P := twoFibreProductStack f T.map
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f T.map
    let q : StackInGroupoids.Hom P (schemeStack T.U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map
    let π := inducedEtaleRingedToposMorphism p hX hP
    let ρ := inducedEtaleRingedToposMorphism q hT hP
    let i := inducedEtaleRingedToposMorphism e.hom hP hU
    let ν := inducedEtaleRingedToposMorphism (schemeStackMap k) hT hU
    let Lπ := ringedToposTotalLeftPullback.{u + 1} _ _ π
    let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρ
    let Li := ringedToposTotalLeftPullback.{u + 1} _ _ i
    let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ ν
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    letI : Li.Braided := pullback_symmetric_monoidal _ _ i
    let α := dmEtaleDerivedTriangleComparison q e.hom (schemeStackMap k) a hP hT hU
    let β := mateEquiv (derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj
      ((Functor.leftUnitor Lν).hom ≫ α.inv)
    Li.IsEquivalence ∧ (∀ B, IsIso (β.app B)) ∧
      ∃ H_U : SheafOfModules.{u + 1} (Oet (schemeStack U)),
        SheafOfModules.isFiniteLocallyFree (Oet (schemeStack U)) H_U ∧
        Nonempty (Li.obj (Lπ.obj A) ≅
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u + 1} (Oet (schemeStack U))) 0).obj H_U)⟦m⟧) := by
  let hT : IsDeligneMumford (schemeStack T.U) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
  let hU : IsDeligneMumford (schemeStack U) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
  let Pstk := twoFibreProductStack f T.map
  let pMap : StackInGroupoids.Hom Pstk X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f T.map
  let qMap : StackInGroupoids.Hom Pstk (schemeStack T.U) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map
  let πm := inducedEtaleRingedToposMorphism pMap hX hP
  let ρm := inducedEtaleRingedToposMorphism qMap hT hP
  let im := inducedEtaleRingedToposMorphism e.hom hP hU
  let iInvM := inducedEtaleRingedToposMorphism e.inv hU hP
  let νm := inducedEtaleRingedToposMorphism (schemeStackMap k) hT hU
  let Lπ := ringedToposTotalLeftPullback.{u + 1} _ _ πm
  let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρm
  let Li := ringedToposTotalLeftPullback.{u + 1} _ _ im
  let Linv := ringedToposTotalLeftPullback.{u + 1} _ _ iInvM
  let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ νm
  let αiso := dmEtaleDerivedTriangleComparison qMap e.hom (schemeStackMap k) a hP hT hU
  let unitU := dmEtaleDerivedPullbackCoherence.{u}.choose (schemeStack U) hU
  let unitP := dmEtaleDerivedPullbackCoherence.{u}.choose Pstk hP
  let εiso : Linv ⋙ Li ≅ 𝟭 _ :=
    dmEtaleDerivedTriangleComparison e.inv e.hom
        (𝟙 (schemeStack U).toSchPseudofunctor) e.unit.symm hP hU hU ≪≫ unitU
  let ηiso : Li ⋙ Linv ≅ 𝟭 _ :=
    dmEtaleDerivedTriangleComparison e.hom e.inv
        (𝟙 Pstk.toSchPseudofunctor) e.counit hU hP hP ≪≫ unitP
  let eqvLi := CategoryTheory.Equivalence.mk Li Linv ηiso.symm εiso
  refine ⟨?_, ?_, ?_⟩
  · exact CategoryTheory.Functor.IsEquivalence.mk' Linv ηiso.symm εiso
  · intro B
    let adjH := eqvLi.toAdjunction
    haveI : IsIso adjH.unit := adjH.isIso_unit_of_iso ηiso
    haveI : IsIso adjH.counit := adjH.isIso_counit_of_iso εiso
    have hmate := HodgeAtoms.SchemeEtaleZariski.mate_isIso_of_equivalence_square
      (derivedPullbackDirectImageAdjunction _ _ ρm).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ νm).derivedAdj
      CategoryTheory.Adjunction.id
      adjH
      (fun A => by infer_instance)
      (fun A => by infer_instance)
      (fun A => by infer_instance)
      (fun A => by infer_instance)
      (αiso ≪≫ (Functor.leftUnitor Lν).symm) B
    exact hmate
  · let RX := structureSheafCommRing X.toSchPseudofunctor
    let RP := structureSheafCommRing Pstk.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack U).toSchPseudofunctor
    let HP := (Sheaf.modulePullback RX RP πm).obj H
    let HU := (Sheaf.modulePullback RP RU im).obj HP
    letI := CategoryTheory.instHasSheafifyType (etaleTopology X.toSchPseudofunctor)
    letI := CategoryTheory.instHasSheafifyType (etaleTopology Pstk.toSchPseudofunctor)
    letI := CategoryTheory.instHasSheafifyType (etaleTopology (schemeStack U).toSchPseudofunctor)
    letI : HasSheafify (etaleTopology X.toSchPseudofunctor) AddCommGrpCat.{u + 1} :=
      Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
        (etaleTopology X.toSchPseudofunctor)
    letI : HasSheafify (etaleTopology Pstk.toSchPseudofunctor) AddCommGrpCat.{u + 1} :=
      Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
        (etaleTopology Pstk.toSchPseudofunctor)
    letI : HasSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{u + 1} :=
      Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
        (etaleTopology (schemeStack U).toSchPseudofunctor)
    letI : ∀ Xc, HasSheafify ((etaleTopology X.toSchPseudofunctor).over Xc) AddCommGrpCat.{u + 1} :=
      fun Xc => Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
        ((etaleTopology X.toSchPseudofunctor).over Xc)
    letI : ∀ Xc, HasSheafify ((etaleTopology Pstk.toSchPseudofunctor).over Xc) AddCommGrpCat.{u + 1} :=
      fun Xc => Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
        ((etaleTopology Pstk.toSchPseudofunctor).over Xc)
    letI : ∀ Xc, HasSheafify ((etaleTopology (schemeStack U).toSchPseudofunctor).over Xc) AddCommGrpCat.{u + 1} :=
      fun Xc => Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
        ((etaleTopology (schemeStack U).toSchPseudofunctor).over Xc)
    haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Pstk.toSchPseudofunctor) :=
      etaleSite_hasPullbacks Pstk.toSchPseudofunctor
    have hFLF_HP : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RP) HP :=
      modulePullback_preserves_isFiniteLocallyFree πm hH
    have hFLF_HU : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RU) HU :=
      modulePullback_preserves_isFiniteLocallyFree im hFLF_HP
    haveI := singlePullbackIsIsoOfFiniteLocallyFree RX RP πm H hH
    haveI := singlePullbackIsIsoOfFiniteLocallyFree RP RU im HP hFLF_HP
    letI : Lπ.CommShift ℤ :=
      (Sheaf.ringedToposTotalLeftPullback_structures RX RP πm).1.choose
    letI : Li.CommShift ℤ :=
      (Sheaf.ringedToposTotalLeftPullback_structures RP RU im).1.choose
    let singleH : DerivedCategory (SheafOfModules.{u + 1} (Oet X)) :=
      (DerivedCategory.singleFunctor _ 0).obj H
    let singleHP : DerivedCategory (SheafOfModules.{u + 1} (Oet Pstk)) :=
      (DerivedCategory.singleFunctor _ 0).obj HP
    let singleHU : DerivedCategory (SheafOfModules.{u + 1} (Oet (schemeStack U))) :=
      (DerivedCategory.singleFunctor _ 0).obj HU
    let cπ : Lπ.obj singleH ≅ singleHP :=
      asIso (ringedToposSinglePullbackComparison πm 0 H)
    let ci : Li.obj singleHP ≅ singleHU :=
      asIso (ringedToposSinglePullbackComparison im 0 HP)
    let shπ : Lπ.obj (singleH⟦m⟧) ≅ (Lπ.obj singleH)⟦m⟧ :=
      (Lπ.commShiftIso m).app singleH
    let shi : Li.obj (singleHP⟦m⟧) ≅ (Li.obj singleHP)⟦m⟧ :=
      (Li.commShiftIso m).app singleHP
    let cπm : (Lπ.obj singleH)⟦m⟧ ≅ singleHP⟦m⟧ :=
      (shiftFunctor _ m).mapIso cπ
    refine ⟨HU, hFLF_HU, ⟨?_⟩⟩
    exact Li.mapIso shπ ≪≫ Li.mapIso cπm ≪≫ shi ≪≫
      (shiftFunctor _ m).mapIso ci

/-- An atlas equivalence transports the shifted invertible module, and the right
mate of the induced derived triangle comparison is an isomorphism. -/
@[blueprint "dm_atlas_scheme_projection_derived_comparison"]
theorem dmAtlasSchemeProjectionDerivedComparison
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (T : SmoothAtlas S.toSchPseudofunctor)
    (H : SheafOfModules.{u + 1} (Oet X)) [TauCeti.SheafOfModules.IsInvertible (R := Oet X) H]
    (m : ℤ)
    (U : Scheme.{u})
    (e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
      (twoFibreProductStack f T.map).toSchPseudofunctor)
    (k : U ⟶ T.U)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U).toSchPseudofunctor)
      (G := (schemeStack T.U).toSchPseudofunctor))
      (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map)) (schemeStackMap k))
    (hP : IsDeligneMumford (twoFibreProductStack f T.map)) :
    let hT : IsDeligneMumford (schemeStack T.U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
    let hU : IsDeligneMumford (schemeStack U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let P := twoFibreProductStack f T.map
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f T.map
    let q : StackInGroupoids.Hom P (schemeStack T.U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map
    let π := inducedEtaleRingedToposMorphism p hX hP
    let ρ := inducedEtaleRingedToposMorphism q hT hP
    let i := inducedEtaleRingedToposMorphism e.hom hP hU
    let ν := inducedEtaleRingedToposMorphism (schemeStackMap k) hT hU
    let Lπ := ringedToposTotalLeftPullback.{u + 1} _ _ π
    let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρ
    let Li := ringedToposTotalLeftPullback.{u + 1} _ _ i
    let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ ν
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    letI : Li.Braided := pullback_symmetric_monoidal _ _ i
    let α := dmEtaleDerivedTriangleComparison q e.hom (schemeStackMap k) a hP hT hU
    let β := mateEquiv (derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj
      ((Functor.leftUnitor Lν).hom ≫ α.inv)
    Li.IsEquivalence ∧ (∀ B, IsIso (β.app B)) ∧
      ∃ H_U : SheafOfModules.{u + 1} (Oet (schemeStack U)),
        TauCeti.SheafOfModules.IsInvertible (R := Oet (schemeStack U)) H_U ∧
        Nonempty (Li.obj (Lπ.obj A) ≅
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u + 1} (Oet (schemeStack U))) 0).obj H_U)⟦m⟧) := by
  have hFLF_H : SheafOfModules.isFiniteLocallyFree (Oet X) H := by
    obtain ⟨q, hq⟩ :=
      TauCeti.SheafOfModules.IsInvertible.exists_isInvertible (M := H)
    haveI := hq.isLocallyFreeData
    have hfin : ∀ i, Finite (q.generators i).I := by
      intro i
      haveI := hq.basisSubsingleton i
      infer_instance
    haveI : q.IsFiniteType := { isFiniteType := fun i => ⟨hfin i⟩ }
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  have hgen := dmAtlasSchemeProjectionDerivedComparison_of_isFiniteLocallyFree f hX hS T H hFLF_H
    m U e k a hP
  refine ⟨hgen.1, hgen.2.1, ?_⟩
  let hU : IsDeligneMumford (schemeStack U) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
  let Pstk := twoFibreProductStack f T.map
  let pMap : StackInGroupoids.Hom Pstk X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f T.map
  let πm := inducedEtaleRingedToposMorphism pMap hX hP
  let im := inducedEtaleRingedToposMorphism e.hom hP hU
  let Lπ := ringedToposTotalLeftPullback.{u + 1} _ _ πm
  let Li := ringedToposTotalLeftPullback.{u + 1} _ _ im
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing Pstk.toSchPseudofunctor
  let RU := structureSheafCommRing (schemeStack U).toSchPseudofunctor
  let HP := (Sheaf.modulePullback RX RP πm).obj H
  let HU := (Sheaf.modulePullback RP RU im).obj HP
  haveI hHPinv : TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf RP) HP :=
    isInvertible_modulePullback RX RP πm H
  haveI hHUinv : TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf RU) HU :=
    isInvertible_modulePullback RP RU im HP
  have hFLF_HP : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RP) HP := by
    obtain ⟨q, hq⟩ :=
      TauCeti.SheafOfModules.IsInvertible.exists_isInvertible (M := HP)
    haveI := hq.isLocallyFreeData
    have hfin : ∀ i, Finite (q.generators i).I := by
      intro i
      haveI := hq.basisSubsingleton i
      infer_instance
    haveI : q.IsFiniteType := { isFiniteType := fun i => ⟨hfin i⟩ }
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  haveI := singlePullbackIsIsoOfFiniteLocallyFree RX RP πm H hFLF_H
  haveI := singlePullbackIsIsoOfFiniteLocallyFree RP RU im HP hFLF_HP
  letI : Lπ.CommShift ℤ :=
    (Sheaf.ringedToposTotalLeftPullback_structures RX RP πm).1.choose
  letI : Li.CommShift ℤ :=
    (Sheaf.ringedToposTotalLeftPullback_structures RP RU im).1.choose
  let singleH : DerivedCategory (SheafOfModules.{u + 1} (Oet X)) :=
    (DerivedCategory.singleFunctor _ 0).obj H
  let singleHP : DerivedCategory (SheafOfModules.{u + 1} (Oet Pstk)) :=
    (DerivedCategory.singleFunctor _ 0).obj HP
  let singleHU : DerivedCategory (SheafOfModules.{u + 1} (Oet (schemeStack U))) :=
    (DerivedCategory.singleFunctor _ 0).obj HU
  let cπ : Lπ.obj singleH ≅ singleHP :=
    asIso (ringedToposSinglePullbackComparison πm 0 H)
  let ci : Li.obj singleHP ≅ singleHU :=
    asIso (ringedToposSinglePullbackComparison im 0 HP)
  let shπ : Lπ.obj (singleH⟦m⟧) ≅ (Lπ.obj singleH)⟦m⟧ :=
    (Lπ.commShiftIso m).app singleH
  let shi : Li.obj (singleHP⟦m⟧) ≅ (Li.obj singleHP)⟦m⟧ :=
    (Li.commShiftIso m).app singleHP
  let cπm : (Lπ.obj singleH)⟦m⟧ ≅ singleHP⟦m⟧ :=
    (shiftFunctor _ m).mapIso cπ
  refine ⟨HU, hHUinv, ⟨?_⟩⟩
  exact Li.mapIso shπ ≪≫ Li.mapIso cπm ≪≫ shi ≪≫
    (shiftFunctor _ m).mapIso ci

end HodgeAtoms.Stack

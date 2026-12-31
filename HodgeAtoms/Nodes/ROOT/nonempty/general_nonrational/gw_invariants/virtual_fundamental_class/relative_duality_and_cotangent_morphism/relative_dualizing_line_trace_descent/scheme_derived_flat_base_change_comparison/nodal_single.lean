module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.bounded_above
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.TorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.UniformBound

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option quotPrecheck false in
local notation "αs[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- The derived inverse image of a finite locally free module placed in degree `n` is its
ordinary inverse image placed in degree `n`. -/
theorem derivedPullback_singleFunctor_iso {X Y : Scheme.{u}} (g : X ⟶ Y) (N : Y.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Y N) (n : ℤ) :
    Nonempty (L[g].obj ((DerivedCategory.singleFunctor Y.Modules n).obj N) ≅
      (DerivedCategory.singleFunctor X.Modules n).obj ((Scheme.Modules.pullback g).obj N)) := by
  have hα : IsIso (αs[g].app ((CochainComplex.singleFunctor Y.Modules n).obj N)) := by
    refine isIso_totalLeftDerivedCounit_of_boundedAbove_flat g _ n
      (fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n N i (by omega))
      fun i => ?_
    by_cases hi : i = n
    · subst hi
      let _ : MonoidalPreadditive (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) :=
        TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
      exact (exactFunctor (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
          (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).prop_of_iso
        ((MonoidalCategory.tensoringLeft (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N).symm)
        (isFiniteLocallyFree_flat Y.sheaf N hN)
    · exact isZero_flat Y.sheaf _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n N i hi)
  have h : IsIso (derivedSingleCochainComparison (Scheme.Modules.pullback g) L[g] αs[g] n N) := by
    rw [derivedSingleCochainComparison_eq_public]
    exact IsIso.comp_isIso
  exact ⟨@asIso _ _ _ _ _ h⟩

/-- For a prestable family of curves over a quasi-compact quasi-separated scheme, any base
change between such schemes, and a finite locally free module placed in one degree, the derived
direct image commutes with the base change. -/
private theorem derivedPushforwardBaseChange_singleFunctor_isIso {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) [PrestableFamily f] (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (N : C.Modules) (hNqc : N.IsQuasicoherent) (n : ℤ) :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) := by
  have : Flat f := FamilyOfCurves.toFlat
  have hTor : Stacks.AlgebraicGeometry.TorIndependent f g :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_left f g
  exact schemeDerivedPushforwardBaseChange_isIso_of_stacks f g g' f' sq.w _
    (Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent sq hTor _
      (fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree N hNqc n i))

/-- For a prestable family of curves over a quasi-compact quasi-separated scheme, any base
change between such schemes, and a finite locally free module placed in one degree, the derived
base-change comparison on schemes agrees with the étale one. -/
theorem isSchemeDerivedFlatBaseChangeComparison_of_prestableFamily {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) [PrestableFamily f] (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) (n : ℤ) :
    IsSchemeDerivedFlatBaseChangeComparison f g f' g' sq
      ((DerivedCategory.singleFunctor C.Modules n).obj N) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  have hN' : Scheme.Modules.isFiniteLocallyFree C' ((Scheme.Modules.pullback g').obj N) := by
    have h := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨N, hN⟩).property
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  have hNqc : N.IsQuasicoherent := by
    have : N.IsFinitePresentation := hN.2
    infer_instance
  have hu : IsIso (schemeFlatBaseChangeCmpU f g
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) := by
    obtain ⟨b, hb⟩ := Stacks.Duality.exists_isLE_derivedPushforward_obj f
    have hle := hb ((DerivedCategory.singleFunctor C.Modules n).obj N)
      (fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree N hNqc n i)
      n inferInstance
    rw [schemeFlatBaseChangeCmpU_eq]
    exact nativeEtaleDerivedPullbackComparison_isIso_of_isLE g _ (n + b)
  have hv : IsIso (schemeFlatBaseChangeCmpV g'
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) := by
    rw [schemeFlatBaseChangeCmpV_eq]
    exact nativeEtaleDerivedPullbackComparison_isIso_of_isLE g' _ n
  have ha : IsIso (schemeFlatBaseChangeCmpA f
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) := by
    rw [schemeFlatBaseChangeCmpA_eq]
    exact nativeEtaleDerivedPushforwardComparison_isIso_singleFunctor f N hN n
  have hb : IsIso (schemeFlatBaseChangeCmpB f' g'
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) := by
    obtain ⟨e⟩ := derivedPullback_singleFunctor_iso g' N hN n
    rw [schemeFlatBaseChangeCmpB_eq]
    exact (NatTrans.isIso_app_iff_of_iso (nativeEtaleDerivedPushforwardComparison f') e).mpr
      (nativeEtaleDerivedPushforwardComparison_isIso_singleFunctor f' _ hN' n)
  have hc : IsIso (schemeFlatBaseChangeCmpC f f' g g' sq
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) := by
    rw [show schemeFlatBaseChangeCmpC f f' g g' sq
        ((DerivedCategory.singleFunctor C.Modules n).obj N) =
        (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
          ((DerivedCategory.singleFunctor C.Modules n).obj N) from
      congrArg (fun h => (Scheme.Modules.derivedPushforwardBaseChange f f' g g' h).app
        ((DerivedCategory.singleFunctor C.Modules n).obj N)) (proof_irrel _ ⟨sq.w⟩)]
    exact derivedPushforwardBaseChange_singleFunctor_isIso f g f' g' sq N hNqc n
  have hsq : schemeFlatBaseChangeLhs f g f' g' sq
        ((DerivedCategory.singleFunctor C.Modules n).obj N) =
      schemeFlatBaseChangeRhs f g f' g' sq
        ((DerivedCategory.singleFunctor C.Modules n).obj N) :=
    schemeMateAgreement f g f' g' sq ((DerivedCategory.singleFunctor C.Modules n).obj N)
  exact IsSchemeDerivedFlatBaseChangeComparison_of_components f g f' g' sq _ hu hv ha hb
    (etaleDerivedBaseChangeSchemeApex_isIso_of_components f g f' g' sq _ hu hv ha hb hc hsq) hsq

/-- For a prestable family of curves over a quasi-compact quasi-separated scheme, any base
change between such schemes, and a finite locally free module placed in one degree, the
étale derived base-change comparison is an isomorphism. -/
theorem schemeFlatBaseChangeCmpCE_isIso_of_prestableFamily {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) [PrestableFamily f] (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) (n : ℤ) :
    IsIso (schemeFlatBaseChangeCmpCE f g f' g' sq
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) :=
  ((IsSchemeDerivedFlatBaseChangeComparison_iff_components f g f' g' sq _).mp
    (isSchemeDerivedFlatBaseChangeComparison_of_prestableFamily f g f' g' sq N hN n)).2.2.2.2.1

end HodgeAtoms.SchemeEtaleZariski

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtalePullbackComparisonIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeNodalCoefficientBaseChangeShifted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.TorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Family

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open HodgeAtoms

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0

local notation "ω[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "W[" f ", " V "]" => SheafOfModules.dual V ⊗ ω[f]

theorem schemeDerivedSheafBaseChange_isIso_of_isFiniteLocallyFree
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) [PrestableFamily f]
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    IsIso (schemeDerivedSheafBaseChange f f' g g' sq.w V) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  letI : Flat f := TauCeti.AlgebraicGeometry.FamilyOfCurves.toFlat
  letI : QuasiCompact f := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).2 inferInstance
  letI : QuasiSeparated f := AlgebraicGeometry.IsSeparated.instQuasiSeparated f
  have hTor : Stacks.AlgebraicGeometry.TorIndependent f g :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_left f g
  have hVqc : V.IsQuasicoherent := by
    have : V.IsFinitePresentation := hV.2
    infer_instance
  have hMqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor C.Modules i).obj ((single[C]).obj V)).IsQuasicoherent :=
    fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree V hVqc 0 i
  haveI : IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
      ((single[C]).obj V)) :=
    schemeDerivedPushforwardBaseChange_isIso_of_stacks f g g' f' sq.w _
      (Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent sq hTor _ hMqc)
  haveI : IsIso (schemeDegreeZeroPullbackComparison g' V) :=
    schemeDegreeZeroPullbackComparison_isIso_of_flat g' V
      (schemeFiniteLocallyFree_flat C V hV)
  unfold schemeDerivedSheafBaseChange
  exact IsIso.comp_isIso

theorem schemePullbackDualComparison_isIso_of_isFiniteLocallyFree
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    letI : V.IsQuasicoherent := by
      have : V.IsFinitePresentation := hV.2
      infer_instance
    IsIso (schemePullbackDualComparison g' V) := by
  have h2 : IsIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
      g' ⟨V, hV⟩).hom.hom := by infer_instance
  rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom] at h2
  rw [schemePullbackDualComparison_def]
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h2)

theorem schemeCoefficientPullback_isIso_of_isFiniteLocallyFree
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V ω : C.Modules) (ω' : C'.Modules)
    (bω : (Scheme.Modules.pullback g').obj ω ⟶ ω')
    (hV : Scheme.Modules.isFiniteLocallyFree C V) [IsIso bω] :
    letI : V.IsQuasicoherent := by
      have : V.IsFinitePresentation := hV.2
      infer_instance
    IsIso (schemeCoefficientPullback g' V ω ω' bω) := by
  haveI : V.IsQuasicoherent := by
    have : V.IsFinitePresentation := hV.2
    infer_instance
  rw [schemeCoefficientPullback_def]
  haveI : IsIso (schemePullbackDualComparison g' V) :=
    schemePullbackDualComparison_isIso_of_isFiniteLocallyFree g' V hV
  exact IsIso.comp_isIso

theorem schemeNodalCoefficientBaseChange_isIso
    {S C S' C' : Scheme.{0}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
    [PrestableFamily f] (sq : IsPullback g' f' f g) (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    IsIso (schemeNodalCoefficientBaseChange sq V hV) := by
  haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  haveI : V.IsQuasicoherent := by
    have : V.IsFinitePresentation := hV.2
    infer_instance
  have hω : Scheme.Modules.isFiniteLocallyFree C ω[f] :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨ω[f], schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)⟩).property
  have hD : Scheme.Modules.isFiniteLocallyFree C (SheafOfModules.dual V) := by
    letI := hV.1
    letI := hV.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) V
  have hW : Scheme.Modules.isFiniteLocallyFree C W[f, V] :=
    ObjectProperty.prop_tensor hD hω
  unfold schemeNodalCoefficientBaseChange
  dsimp only
  haveI : IsIso (schemeDerivedSheafBaseChange f f' g g' sq.w W[f, V]) :=
    schemeDerivedSheafBaseChange_isIso_of_isFiniteLocallyFree f g g' f' sq W[f, V] hW
  haveI : IsIso (schemeCoefficientPullback g' V ω[f] ω[f']
      ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
        (inferInstance : PrestableFamily f) sq).hom) :=
    schemeCoefficientPullback_isIso_of_isFiniteLocallyFree g' V ω[f] ω[f'] _ hV
  exact IsIso.comp_isIso

theorem schemeNodalCoefficientBaseChangeShifted_isIso
    {S C S' C' : Scheme.{0}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
    [PrestableFamily f] (sq : IsPullback g' f' f g) (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    IsIso (schemeNodalCoefficientBaseChangeShifted sq V hV) := by
  haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  haveI h0 : IsIso (schemeNodalCoefficientBaseChange sq V hV) :=
    schemeNodalCoefficientBaseChange_isIso sq V hV
  unfold schemeNodalCoefficientBaseChangeShifted
  let lShift := totalLeftDerivedShiftIso
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)
  haveI hL : IsIso (lShift.hom.app (R[f].obj ((single[C]).obj W[f, V]))) := by
    haveI hIso : IsIso lShift.hom := Iso.isIso_hom lShift
    exact NatIso.isIso_app_of_isIso lShift.hom _
  haveI hmap : IsIso ((shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
      (schemeNodalCoefficientBaseChange sq V hV)) := Functor.map_isIso _ _
  exact IsIso.comp_isIso

end HodgeAtoms


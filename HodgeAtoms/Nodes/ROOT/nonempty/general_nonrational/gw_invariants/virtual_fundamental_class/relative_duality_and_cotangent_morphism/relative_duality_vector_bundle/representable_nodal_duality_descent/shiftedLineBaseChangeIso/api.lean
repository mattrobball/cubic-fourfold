module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodalCoefficientBaseChangeIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Curves.Prestable

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory
open HodgeAtoms

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0

theorem schemeDerivedPushforwardBaseChange_single_isIso_of_isFiniteLocallyFree
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) [PrestableFamily f]
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V) (n : ℤ) :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
      ((DerivedCategory.singleFunctor C.Modules n).obj V)) := by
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
      ((DerivedCategory.homologyFunctor C.Modules i).obj
        ((DerivedCategory.singleFunctor C.Modules n).obj V)).IsQuasicoherent :=
    fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree V hVqc n i
  exact schemeDerivedPushforwardBaseChange_isIso_of_stacks f g g' f' sq.w _
    (Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent sq hTor _ hMqc)

theorem schemeDerivedPushforwardBaseChange_nodalLine_isIso
    {C T C' T' : Scheme.{0}} {q : C ⟶ T} [PrestableFamily q] {q' : C' ⟶ T'}
    {g : T' ⟶ T} {k : C' ⟶ C} (r_sq : IsPullback k q' q g)
    [CompactSpace T] [CompactSpace C] [QuasiSeparatedSpace T] [QuasiSeparatedSpace C]
    [CompactSpace T'] [CompactSpace C'] [QuasiSeparatedSpace T'] [QuasiSeparatedSpace C'] :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange q q' g k ⟨r_sq.w⟩).app
      ((DerivedCategory.singleFunctor C.Modules (-1)).obj
        (schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)))) := by
  classical
  haveI : PrestableFamily q' := PrestableFamily.of_isPullback r_sq
  let ω := schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)
  have hω : Scheme.Modules.isFiniteLocallyFree C ω :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨ω, schemeNodalDualizingLine_isInvertible (𝟙 T) q q (Category.comp_id q)⟩).property
  exact schemeDerivedPushforwardBaseChange_single_isIso_of_isFiniteLocallyFree q g k q' r_sq
    ω hω (-1)

theorem nativeEtaleShiftedLinePullbackComparison_isIso
    {C T C' T' : Scheme.{0}} {q : C ⟶ T} [PrestableFamily q] {q' : C' ⟶ T'}
    {g : T' ⟶ T} {k : C' ⟶ C} (r_sq : IsPullback k q' q g)
    [CompactSpace T] [CompactSpace C] [QuasiSeparatedSpace T] [QuasiSeparatedSpace C]
    [CompactSpace T'] [CompactSpace C'] [QuasiSeparatedSpace T'] [QuasiSeparatedSpace C'] :
    let M := (DerivedCategory.singleFunctor C.Modules (-1)).obj
      (schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q))
    let J := SchemeEtaleZariski.nativeZariskiDerivedLift C' ⋙
      ringedToposTotalLeftPullback _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C')
    IsIso ((SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison k).app M ≫
      J.map (schemeShiftedLinePullback q q' g k r_sq (inferInstance : PrestableFamily q))) := by
  classical
  intro M J
  haveI : PrestableFamily q' := PrestableFamily.of_isPullback r_sq
  let ω := schemeNodalDualizingLine (𝟙 T) q q (Category.comp_id q)
  have hω : Scheme.Modules.isFiniteLocallyFree C ω :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨ω, schemeNodalDualizingLine_isInvertible (𝟙 T) q q (Category.comp_id q)⟩).property
  haveI h1 : IsIso ((SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison k).app M) :=
    nativeEtaleDerivedPullbackComparison_single_isIso_of_flat k ω hω (-1)
  haveI hL : IsIso (schemeShiftedLinePullback q q' g k r_sq
      (inferInstance : PrestableFamily q)) :=
    schemeShiftedLinePullback_isIso q q' g k r_sq _
  haveI h2 : IsIso (J.map (schemeShiftedLinePullback q q' g k r_sq
      (inferInstance : PrestableFamily q))) :=
    Functor.map_isIso _ _
  exact IsIso.comp_isIso

theorem nativeEtaleDegreeZeroPullbackComparison_isIso_of_isFiniteLocallyFree
    {C C' : Scheme.{0}} (k : C' ⟶ C) (N : C.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree C N) :
    let J := SchemeEtaleZariski.nativeZariskiDerivedLift C' ⋙
      ringedToposTotalLeftPullback _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism C')
    IsIso ((SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison k).app
        ((DerivedCategory.singleFunctor C.Modules 0).obj N) ≫
      J.map (schemeDegreeZeroPullbackComparison k N)) := by
  classical
  intro J
  haveI h1 : IsIso ((SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison k).app
      ((DerivedCategory.singleFunctor C.Modules 0).obj N)) :=
    nativeEtaleDerivedPullbackComparison_single_isIso_of_flat k N hN 0
  haveI hz : IsIso (schemeDegreeZeroPullbackComparison k N) :=
    schemeDegreeZeroPullbackComparison_isIso_of_flat k N
      (schemeFiniteLocallyFree_flat C N hN)
  haveI h2 : IsIso (J.map (schemeDegreeZeroPullbackComparison k N)) :=
    Functor.map_isIso _ _
  exact IsIso.comp_isIso

end HodgeAtoms


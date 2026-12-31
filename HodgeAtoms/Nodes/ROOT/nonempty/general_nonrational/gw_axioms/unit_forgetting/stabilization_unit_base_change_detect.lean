module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.fibre_detect_is_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.native_derived_pullback_iso_stacks
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Triangulated
import StacksFrontier.Homology.DerivedCategory.Bridge.Pullback
import StacksFrontier.AlgebraicGeometry.InternalHomEvaluation.SliceCoherentTransport
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.NoetherianCoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeOpen
import StacksFrontier.AlgebraicGeometry.DerivedCoherent.Modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.proper_pushforward_unit_coherent_bounded
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- Derived pullbacks of the structure-sheaf unit along the fibres over all
geometric points of the base jointly detect that it is an isomorphism. -/
@[blueprint "stabilization_unit_base_change_detect"]
theorem stabilizationUnitBaseChange_detect
    {S C C' : AlgebraicGeometry.Scheme.{u}}
    (p : C ⟶ S) (ρ : C' ⟶ C)
    [AlgebraicGeometry.IsLocallyNoetherian S]
    [AlgebraicGeometry.IsProper p]
    [AlgebraicGeometry.IsProper (ρ ≫ p)]
    [AlgebraicGeometry.Flat p]
    [AlgebraicGeometry.Flat (ρ ≫ p)]
    [AlgebraicGeometry.IsProper ρ]
    [AlgebraicGeometry.LocallyOfFinitePresentation ρ]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : AlgebraicGeometry.Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S),
      let hh := pullback.fst p s
      IsIso (L[hh].map (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ))) :
    IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ) := by
  obtain ⟨Z, b, c, hT⟩ :=
    Pretriangulated.distinguished_cocone_triangle
      (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ)
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 ?_
  refine isZero_of_forall_isZero_derivedPullback_geometric_fibre p Z ?_ ?_ ?_
  · intro n
    haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    haveI : IsLocallyNoetherian C' := LocallyOfFiniteType.isLocallyNoetherian ρ
    have h1 : ∀ k : ℤ, Stacks.Root.SheafOfModules.IsCoherent
        ((DerivedCategory.homologyFunctor C.Modules k).obj
          (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C)) := by
      intro k
      by_cases hk : k = 0
      · subst hk
        exact Stacks.AlgebraicGeometry.isCoherent_of_modulesIso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso C.Modules 0).app
            (SheafOfModules.unit C.ringCatSheaf)).symm
          (Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit C)
      · have hz : IsZero ((DerivedCategory.homologyFunctor C.Modules k).obj
            (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C)) :=
          ((DerivedCategory.homologyFunctorFactors C.Modules k).app
            ((CochainComplex.singleFunctor C.Modules 0).obj
              (SheafOfModules.unit C.ringCatSheaf))).isZero_iff.mpr
            (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ k hk)
        exact (Stacks.AlgebraicGeometry.coherentInModules C).prop_of_isZero hz
    have h2 := (properDerivedPushforwardUnit_coherent_bounded ρ).1
    have hRoot : Stacks.Root.SheafOfModules.IsCoherent
        ((DerivedCategory.homologyFunctor C.Modules n).obj Z) :=
      Stacks.Duality.isCoherent_homology_obj₃_of_distinguished _ hT h1 h2 n
    exact (locally_noetherian_qc_module_iff_coherent _).mpr
      ((Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_iff_isQuasicoherent_and_isFiniteType
        _).mp hRoot)
  · intro U hU
    haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
    obtain ⟨m, hm⟩ := (properDerivedPushforwardUnit_coherent_bounded ρ).2 U hU
    refine ⟨max m 0, fun n hn x hxU => ?_⟩
    have hZV : ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj Z).IsLE
        (max m 0) := by
      have htriR := (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.map_distinguished
        _ (Pretriangulated.rot_of_distTriang _ hT)
      have hOV : ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
          (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C)).IsLE (max m 0) := by
        rw [DerivedCategory.isLE_iff]
        intro i hi
        have hi0 : i ≠ 0 := by omega
        have hz : IsZero ((DerivedCategory.homologyFunctor C.Modules i).obj
            (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C)) :=
          ((DerivedCategory.homologyFunctorFactors C.Modules i).app
            ((CochainComplex.singleFunctor C.Modules 0).obj
              (SheafOfModules.unit C.ringCatSheaf))).isZero_iff.mpr
            (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ i hi0)
        exact ((Scheme.Modules.restrictFunctor U.ι).map_isZero hz).of_iso
          ((Stacks.AlgebraicGeometry.Scheme.Modules.homologyFunctor_mapDerivedCategory_restrictFunctor_iso
            U.ι i).app _)
      have hRV : ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
          ((Stacks.Duality.derivedPushforward ρ).obj
            (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C'))).IsLE
          (max m 0) :=
        DerivedCategory.TStructure.t.isLE_of_le _ m (max m 0) (le_max_left _ _)
      haveI := hOV
      haveI hshift0 : ((((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
          (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C))⟦1⟧).IsLE
          (max m 0 - 1)) :=
        DerivedCategory.TStructure.t.isLE_shift _ _ 1 _ (by ring)
      have hshift1 : ((((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
          (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C))⟦1⟧).IsLE
          (max m 0)) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (max m 0 - 1) (max m 0) (by omega)
      haveI := hshift1
      haveI hshift1' : (((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory ⋙
          shiftFunctor (DerivedCategory U.toScheme.Modules) 1).obj
          (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C)).IsLE (max m 0) :=
        hshift1
      have hshift : ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
          ((AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C)⟦1⟧)).IsLE (max m 0) :=
        DerivedCategory.TStructure.t.isLE_of_iso
          (((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.commShiftIso 1).app _).symm _
      exact DerivedCategory.TStructure.t.isLE₂ _ htriR _ hRV hshift
    have hzV : IsZero ((DerivedCategory.homologyFunctor U.toScheme.Modules n).obj
        ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj Z)) :=
      (@DerivedCategory.isLE_iff _ _ _ (HasDerivedCategory.standard _) _ _).mp hZV n hn
    have e := (Stacks.AlgebraicGeometry.Scheme.Modules.homologyFunctor_mapDerivedCategory_restrictFunctor_iso
      U.ι n).app Z
    have estalk := ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{u} _ ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (⟨x, hxU⟩ : U.toScheme)).mapIso e)
    have hstalkrestr := AlgebraicGeometry.PresheafedSpace.restrictStalkIso
      ⟨C, ((DerivedCategory.homologyFunctor C.Modules n).obj Z).presheaf⟩
      U.isOpenEmbedding (⟨x, hxU⟩ : U.toScheme)
    have h1 : IsZero ((((DerivedCategory.homologyFunctor U.toScheme.Modules n).obj
        ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj Z)).presheaf.stalk
        (⟨x, hxU⟩ : U.toScheme))) :=
      AddCommGrpCat.isZero_iff_subsingleton.mpr
        ((AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).mp hzV
          (⟨x, hxU⟩ : U.toScheme))
    exact hstalkrestr.isZero_iff.mp (estalk.isZero_iff.mp h1)
  · intro K _ _ s
    dsimp only
    haveI : IsIso (L[pullback.fst p s].map
        (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ)) := h K s
    let η := AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ
    let natIso := HodgeAtoms.SchemeEtaleZariski.nativeDerivedPullbackIsoStacks
      (pullback.fst p s)
    let compIsoC := Stacks.AlgebraicGeometry.Scheme.Modules.schemeModulesComparisonFunctorIso C
    let compIsoF := Stacks.AlgebraicGeometry.Scheme.Modules.schemeModulesComparisonFunctorIso
      (pullback p s)
    let eStd := Stacks.StacksDraft.DerivedModel.schemeDerivedPullbackStandardModelEquivIso
      (pullback.fst p s)
    let natIso2 : L[pullback.fst p s] ⋙
        (Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv (pullback p s)).functor ≅
        (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _
          (pullback.fst p s).toLRSHom.toShHom (HasDerivedCategory.standard _)
          (HasDerivedCategory.standard _) inferInstance) ⋙
        (Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv (pullback p s)).functor :=
      (Functor.isoWhiskerLeft (L[pullback.fst p s]) compIsoF.symm) ≪≫ natIso ≪≫
        (Functor.isoWhiskerRight compIsoC
          (Stacks.Duality.derivedPullback (pullback.fst p s))) ≪≫ eStd.symm
    have hisoPB : IsIso ((@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _
        (pullback.fst p s).toLRSHom.toShHom (HasDerivedCategory.standard _)
        (HasDerivedCategory.standard _) inferInstance).map η) :=
      (isIso_iff_of_reflects_iso _
        (Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv (pullback p s)).functor).mp
        ((NatIso.isIso_map_iff natIso2 η).mp
          (inferInstanceAs (IsIso ((Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv
            (pullback p s)).functor.map (L[pullback.fst p s].map η)))))
    have hz1 : IsZero ((@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _
        (pullback.fst p s).toLRSHom.toShHom (HasDerivedCategory.standard _)
        (HasDerivedCategory.standard _) inferInstance).obj Z) :=
      (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
        ((@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _
          (pullback.fst p s).toLRSHom.toShHom (HasDerivedCategory.standard _)
          (HasDerivedCategory.standard _) inferInstance).map_distinguished _ hT)).2 hisoPB
    have hz2 : IsZero ((Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv
        (pullback p s)).functor.obj (L[pullback.fst p s].obj Z)) :=
      (natIso2.app Z).isZero_iff.mpr
        ((Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv
          (pullback p s)).functor.map_isZero hz1)
    exact ((Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv
        (pullback p s)).inverse.map_isZero hz2).of_iso
      ((Stacks.AlgebraicGeometry.Scheme.Modules.derivedModelEquiv
        (pullback p s)).unitIso.app (L[pullback.fst p s].obj Z))

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_mate_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
public import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ZL[" X "]" => (zariskiLiftedCommRingSheaf.{0, 1} X).1

/-- A proper flat finitely presented morphism of schemes with quasi-compact quasi-separated
source and target and a finite locally free module with vanishing positive fibre cohomology:
the étale derived direct image of the étale realization of the module placed in degree zero is
concentrated in degree zero, with degree-zero object the étale realization of the ordinary
pushforward. -/
theorem etaleSchemeDerivedPushforward_concentrated {Z W : Scheme.{0}} (f : Z ⟶ W)
    [CompactSpace Z] [CompactSpace W] [QuasiSeparatedSpace Z] [QuasiSeparatedSpace W]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (hfib : ∀ (s : W) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (f.fiberι s)).obj E) i)) :
    let hZ : IsDeligneMumford (schemeStack Z) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
    let hW : IsDeligneMumford (schemeStack W) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hW hZ
    Nonempty
      (((unboundedTotalDirectImage φ).obj
          (((nativeZariskiDerivedLift Z) ⋙
            ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism Z)).obj
            ((DerivedCategory.singleFunctor Z.Modules 0).obj E))) ≅
        (DerivedCategory.singleFunctor
          (SheafOfModules.{1} (ringCatSheaf
            (structureSheafCommRing (schemeStack W).toSchPseudofunctor))) 0).obj
          ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} W).1
            (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
            (etaleZariskiRingedToposMorphism W)).obj
            ((nativeZariskiModuleLift W).obj ((Scheme.Modules.pushforward f).obj E)))) := by
  intro hZ hW φ
  classical
  let RZ := SheafOfModules.{1} (ringCatSheaf (ZL[Z]))
  let RW := SheafOfModules.{1} (ringCatSheaf (ZL[W]))
  let OZ := SheafOfModules.{1} (Oet[schemeStack Z])
  let OW := SheafOfModules.{1} (Oet[schemeStack W])
  let εZ := etaleZariskiRingedToposMorphism Z
  let εW := etaleZariskiRingedToposMorphism W
  let LεZ := ringedToposTotalLeftPullback (ZL[Z]) (RingEt[schemeStack Z]) εZ
  let LεW := ringedToposTotalLeftPullback (ZL[W]) (RingEt[schemeStack W]) εW
  let JZ := nativeZariskiDerivedLift Z
  let FX := nativeZariskiModuleLift Z
  let FW := nativeZariskiModuleLift W
  let A := JZ.obj ((DerivedCategory.singleFunctor Z.Modules 0).obj E)
  let hFin : Scheme.Modules.isFiniteLocallyFree W ((Scheme.Modules.pushforward f).obj E) :=
    (HodgeAtoms.acyclicPushforwardBaseChange f E hE hfib).1
  -- QZ for A
  have hQZ : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (ZL[Z]))
      ((DerivedCategory.homologyFunctor RZ i).obj A) := by
    intro i
    have hExact := nativeZariskiModuleLift_exact Z
    letI : FX.Additive := hExact.1
    letI : PreservesFiniteLimits FX := hExact.2.1
    letI : PreservesFiniteColimits FX := hExact.2.2
    have hHom : (DerivedCategory.homologyFunctor RZ i).obj A ≅
        FX.obj ((DerivedCategory.homologyFunctor Z.Modules i).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj E)) :=
      (Functor.mapDerivedCategoryCompHomologyFunctorIso FX i).app
        ((DerivedCategory.singleFunctor Z.Modules 0).obj E)
    by_cases hi : i = 0
    · subst hi
      let eQ : (DerivedCategory.singleFunctor Z.Modules 0).obj E ≅
          (DerivedCategory.Q (C := Z.Modules)).obj
            ((CochainComplex.singleFunctor Z.Modules 0).obj E) :=
        asIso ((DerivedCategory.singleFunctorIsoCompQ Z.Modules 0).hom.app E)
      let eH : (DerivedCategory.homologyFunctor Z.Modules 0).obj
            ((DerivedCategory.singleFunctor Z.Modules 0).obj E) ≅ E :=
        ((DerivedCategory.homologyFunctor Z.Modules 0).mapIso eQ) ≪≫
        ((DerivedCategory.homologyFunctorFactors Z.Modules 0).app
          ((CochainComplex.singleFunctor Z.Modules 0).obj E)) ≪≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 E)
      have hq : SheafOfModules.isQuasicoherent (ringCatSheaf (ZL[Z]))
          (FX.obj ((DerivedCategory.homologyFunctor Z.Modules 0).obj
            ((DerivedCategory.singleFunctor Z.Modules 0).obj E))) :=
        ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf (ZL[Z])))
          (FX.mapIso eH).symm (nativeZariskiModuleLift_isQuasicoherent E hE)
      exact ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf (ZL[Z])))
        hHom.symm hq
    · have hz : IsZero ((DerivedCategory.homologyFunctor Z.Modules i).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj E)) :=
        Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
          E (i := 0) (j := i) hi
      have hz' : IsZero (FX.obj ((DerivedCategory.homologyFunctor Z.Modules i).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj E))) :=
        FX.map_isZero hz
      have hq : SheafOfModules.isQuasicoherent (ringCatSheaf (ZL[Z]))
          (FX.obj ((DerivedCategory.homologyFunctor Z.Modules i).obj
            ((DerivedCategory.singleFunctor Z.Modules 0).obj E))) :=
        Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero hz'
      exact ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf (ZL[Z])))
        hHom.symm hq
  -- zariski concentration
  obtain ⟨eZ0⟩ := zariskiLiftedDerivedPushforward_concentrated f E hE hfib
  -- etale mate iso
  have hMate : IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A) :=
    schemeEtaleZariskiDerivedMate_isIso f A hQZ
  -- single pullback iso on W
  have hFLFW : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ZL[W]))
      (FW.obj ((Scheme.Modules.pushforward f).obj E)) :=
    nativeZariskiModuleLift_isFiniteLocallyFree _ hFin
  have hSingleW : IsIso (ringedToposSinglePullbackComparison εW 0
      (FW.obj ((Scheme.Modules.pushforward f).obj E))) :=
    singlePullbackIsIsoOfFiniteLocallyFree
      (ZL[W]) (RingEt[schemeStack W]) εW
      (FW.obj ((Scheme.Modules.pushforward f).obj E)) hFLFW
  refine ⟨?_⟩
  exact (@asIso _ _ _ _ _ hMate).symm ≪≫
    LεW.mapIso eZ0 ≪≫
    @asIso _ _ _ _ _ hSingleW

end HodgeAtoms.Stack

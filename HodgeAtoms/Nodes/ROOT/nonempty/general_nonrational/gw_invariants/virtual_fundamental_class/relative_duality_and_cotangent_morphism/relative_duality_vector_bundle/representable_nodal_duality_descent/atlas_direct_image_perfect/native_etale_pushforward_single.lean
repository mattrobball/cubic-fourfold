module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.native_zariski_derived_pushforward_comparison_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_mate_iso
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- The lift to the enlarged Zariski site of a finite locally free module is quasi-coherent. -/
private theorem nativeZariskiModuleLift_isQuasicoherent_of_isFiniteLocallyFree {C : Scheme.{u}}
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)
      ((nativeZariskiModuleLift C).obj N) :=
  ObjectProperty.prop_of_iso
    (P := SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1))
    ((nativeZariskiModuleLift C).mapIso (cokernelZeroIsoTarget (X := N) (Y := N)))
    (nativeZariskiModuleLift_cokernel_isQuasicoherent
      (M' := (⟨N, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf C))
      (M := (⟨N, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf C)) 0)

/-- The lift to the enlarged Zariski site of a finite locally free module placed in one
degree has quasi-coherent homology in every degree. -/
theorem nativeZariskiDerivedLift_singleFunctor_homology_isQuasicoherent {C : Scheme.{u}}
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) (n i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) i).obj
        ((nativeZariskiDerivedLift C).obj
          ((DerivedCategory.singleFunctor C.Modules n).obj N))) := by
  let FC := nativeZariskiModuleLift C
  have hExact := nativeZariskiModuleLift_exact C
  letI : FC.Additive := hExact.1
  letI : PreservesFiniteLimits FC := hExact.2.1
  letI : PreservesFiniteColimits FC := hExact.2.2
  have hHom : (DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) i).obj
        ((nativeZariskiDerivedLift C).obj ((DerivedCategory.singleFunctor C.Modules n).obj N)) ≅
      FC.obj ((DerivedCategory.homologyFunctor C.Modules i).obj
        ((DerivedCategory.singleFunctor C.Modules n).obj N)) :=
    (Functor.mapDerivedCategoryCompHomologyFunctorIso FC i).app
      ((DerivedCategory.singleFunctor C.Modules n).obj N)
  refine ObjectProperty.prop_of_iso
    (P := SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1))
    hHom.symm ?_
  by_cases hi : i = n
  · subst hi
    let eQ : (DerivedCategory.singleFunctor C.Modules i).obj N ≅
        (DerivedCategory.Q (C := C.Modules)).obj
          ((CochainComplex.singleFunctor C.Modules i).obj N) :=
      asIso ((DerivedCategory.singleFunctorIsoCompQ C.Modules i).hom.app N)
    let eH : (DerivedCategory.homologyFunctor C.Modules i).obj
          ((DerivedCategory.singleFunctor C.Modules i).obj N) ≅ N :=
      ((DerivedCategory.homologyFunctor C.Modules i).mapIso eQ) ≪≫
      ((DerivedCategory.homologyFunctorFactors C.Modules i).app
        ((CochainComplex.singleFunctor C.Modules i).obj N)) ≪≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) i N)
    exact ObjectProperty.prop_of_iso
      (P := SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1))
      (FC.mapIso eH).symm (nativeZariskiModuleLift_isQuasicoherent_of_isFiniteLocallyFree N hN)
  · have hz : IsZero ((DerivedCategory.homologyFunctor C.Modules i).obj
        ((DerivedCategory.singleFunctor C.Modules n).obj N)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
        N (i := n) (j := i) hi
    exact Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
      (FC.map_isZero hz)

/-- The lift to the enlarged Zariski site of a finite locally free module placed in degree
zero has quasi-coherent homology in every degree. -/
theorem nativeZariskiDerivedLift_single_homology_isQuasicoherent {C : Scheme.{u}}
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) i).obj
        ((nativeZariskiDerivedLift C).obj
          ((DerivedCategory.singleFunctor C.Modules 0).obj N))) :=
  nativeZariskiDerivedLift_singleFunctor_homology_isQuasicoherent N hN 0 i

/-- For a proper, flat, finitely presented morphism of quasi-compact quasi-separated schemes,
the native-to-étale comparison of derived direct images is an isomorphism at every finite
locally free module placed in one degree. -/
theorem nativeEtaleDerivedPushforwardComparison_isIso_singleFunctor {C T : Scheme.{u}} (q : C ⟶ T)
    [CompactSpace C] [CompactSpace T] [QuasiSeparatedSpace C] [QuasiSeparatedSpace T]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) (n : ℤ) :
    IsIso ((nativeEtaleDerivedPushforwardComparison q).app
      ((DerivedCategory.singleFunctor C.Modules n).obj N)) :=
  nativeEtaleDerivedPushforwardComparison_app_isIso q _
    (nativeZariskiDerivedPushforwardComparison_isIso_of_isGE q _ n)
    (schemeEtaleZariskiDerivedMate_isIso q _
      (nativeZariskiDerivedLift_singleFunctor_homology_isQuasicoherent N hN n))

/-- For a proper, flat, finitely presented morphism of quasi-compact quasi-separated schemes,
the native-to-étale comparison of derived direct images is an isomorphism at every finite
locally free module placed in degree zero. -/
theorem nativeEtaleDerivedPushforwardComparison_isIso_single {C T : Scheme.{u}} (q : C ⟶ T)
    [CompactSpace C] [CompactSpace T] [QuasiSeparatedSpace C] [QuasiSeparatedSpace T]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) :
    IsIso ((nativeEtaleDerivedPushforwardComparison q).app
      ((DerivedCategory.singleFunctor C.Modules 0).obj N)) :=
  nativeEtaleDerivedPushforwardComparison_isIso_singleFunctor q N hN 0

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_mate_square_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.native_zariski_derived_pushforward_comparison_isIso
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentSinglePushforwardSpelling
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public section
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
namespace HodgeAtoms
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance 2000] Stacks.SheafOfModules.hasDerivedCategory
local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)

/-- Étale realization detects when a proper direct image is a specified bundle in degree zero. -/
theorem qrrFlowGRRScheme_indexReflect {C T : Scheme.{0}} (q : C ⟶ T)
    [CompactSpace C] [CompactSpace T] [QuasiSeparatedSpace C] [QuasiSeparatedSpace T]
    [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N)
    (B : T.Modules) (hB : Scheme.Modules.isFiniteLocallyFree T B)
    (e : (J[T]).obj ((derivedPushforwardModules q).obj
        ((DerivedCategory.singleFunctor C.Modules 0).obj N)) ≅
      (J[T]).obj ((DerivedCategory.singleFunctor T.Modules 0).obj B)) :
    Nonempty ((derivedPushforwardModules q).obj ((DerivedCategory.singleFunctor C.Modules 0).obj N) ≅
      (DerivedCategory.singleFunctor T.Modules 0).obj B) := by
  rw [← Stacks.Duality.derivedPushforward_eq_derivedPushforwardModules] at e ⊢
  let N₀ := (DerivedCategory.singleFunctor C.Modules 0).obj N
  let K := (Stacks.Duality.derivedPushforward q).obj N₀
  let B₀ := (DerivedCategory.singleFunctor T.Modules 0).obj B
  let Z := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} T).1
  let E := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let QZ : ObjectProperty (DerivedCategory.{1} (SheafOfModules.{1} Z)) := fun A =>
    ∀ i : ℤ, SheafOfModules.isQuasicoherent Z ((DerivedCategory.homologyFunctor _ i).obj A)
  let QE : ObjectProperty (DerivedCategory.{1} (SheafOfModules.{1} E)) := fun A =>
    ∀ i : ℤ, SheafOfModules.isQuasicoherent E ((DerivedCategory.homologyFunctor _ i).obj A)
  let L := nativeZariskiDerivedLift T
  have hK : QZ (L.obj K) := by
    have hc : IsIso ((nativeZariskiDerivedPushforwardComparison q).app N₀) :=
      nativeZariskiDerivedPushforwardComparison_isIso_single q N
    have h := (schemeEtaleZariskiQcOperations q).2.2.2.1
      ((nativeZariskiDerivedLift C).obj N₀)
      (nativeZariskiDerivedLift_singleFunctor_homology_isQuasicoherent N hN 0)
    intro i
    exact (SheafOfModules.isQuasicoherent Z).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso
        (asIso ((nativeZariskiDerivedPushforwardComparison q).app N₀))).symm (h i)
  have hB₀ : QZ (L.obj B₀) :=
    nativeZariskiDerivedLift_singleFunctor_homology_isQuasicoherent B hB 0
  obtain ⟨H, _, adj, _, hu, _⟩ := schemeEtaleZariskiQcMateSquareData q
  let X : QZ.FullSubcategory := ⟨L.obj K, hK⟩
  let Y : QZ.FullSubcategory := ⟨L.obj B₀, hB₀⟩
  have hx := hu X
  have hy := hu Y
  let G := QE.lift (QZ.ι ⋙ ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T))
    (fun A => ((schemeEtaleZariskiQcOperations q).1 T).2.2.2.2 A.obj A.property)
  let w : G.obj X ≅ G.obj Y := QE.isoMk (X := G.obj X) (Y := G.obj Y) e
  let j : L.obj K ≅ L.obj B₀ := QZ.ι.mapIso
    (asIso (adj.unit.app X) ≪≫ H.mapIso w ≪≫ (asIso (adj.unit.app Y)).symm)
  let F := nativeZariskiModuleLift T
  have he := nativeZariskiModuleLift_exact T
  let : F.Additive := he.1
  let : PreservesFiniteLimits F := he.2.1
  let : PreservesFiniteColimits F := he.2.2
  let : F.Full := (nativeZariskiModuleLift_full_and_faithful T).1
  let : F.Faithful := (nativeZariskiModuleLift_full_and_faithful T).2
  have h (i : ℤ) : Nonempty ((DerivedCategory.homologyFunctor T.Modules i).obj K ≅
      (DerivedCategory.homologyFunctor T.Modules i).obj B₀) := by
    let m := Functor.mapDerivedCategoryCompHomologyFunctorIso F i
    exact ⟨F.preimageIso ((m.app K).symm ≪≫
      (DerivedCategory.homologyFunctor (SheafOfModules.{1} Z) i).mapIso j ≪≫ m.app B₀)⟩
  obtain ⟨a⟩ := Stacks.DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero K 0
    (fun i hi => IsZero.of_iso
      (Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
        B (i := 0) (j := i) hi) (h i).some)
  exact ⟨a ≪≫ (DerivedCategory.singleFunctor T.Modules 0).mapIso
    ((h 0).some ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso T.Modules 0).app B)⟩

end HodgeAtoms

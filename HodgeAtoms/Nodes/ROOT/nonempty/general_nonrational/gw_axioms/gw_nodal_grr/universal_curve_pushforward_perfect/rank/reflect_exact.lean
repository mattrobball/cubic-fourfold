module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_finite_locally_free
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelLocallyFree

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- A short exact sequence of étale realizations of vector bundles descends
to a short exact sequence between the given bundles. -/
theorem exists_shortExact_of_normalChart {X : Scheme.{0}} {V A B : X.Modules}
    (hV : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf V)
    (hA : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf A)
    (hB : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf B)
    {A' B' : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
    (eA : (normalChartEtaleModule X).obj A ≅ A')
    (eB : (normalChartEtaleModule X).obj B ≅ B')
    {a : (normalChartEtaleModule X).obj V ⟶ A'} {b : A' ⟶ B'}
    {w : a ≫ b = 0} (hs : (ShortComplex.mk a b w).ShortExact) :
    ∃ (i : V ⟶ A) (p : A ⟶ B) (z : i ≫ p = 0),
      (ShortComplex.mk i p z).ShortExact ∧
      (normalChartEtaleModule X).map i ≫ eA.hom = a ∧
      (normalChartEtaleModule X).map p ≫ eB.hom = eA.hom ≫ b := by
  classical
  let F := normalChartEtaleModule X
  have : PreservesFiniteColimits (nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.2
  have : PreservesFiniteColimits (Sheaf.modulePullback.{1}
      (zariskiLiftedCommRingSheaf.{0, 1} X).1
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism X)) := by
    have h := Adjunction.leftAdjoint_preservesColimits
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X))
    infer_instance
  have : PreservesFiniteColimits F := inferInstance
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have : Epi b := hs.epi_g
  have : Mono a := hs.mono_f
  obtain ⟨i, hi⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hV hA).2
    (a ≫ eA.inv)
  obtain ⟨p, hp⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hA hB).2
    (eA.hom ≫ b ≫ eB.inv)
  have hi' : F.map i ≫ eA.hom = a := by rw [hi, Category.assoc, eA.inv_hom_id, Category.comp_id]
  have hp' : F.map p ≫ eB.hom = eA.hom ≫ b := by
    rw [hp, Category.assoc, Category.assoc, eB.inv_hom_id, Category.comp_id]
  have z : i ≫ p = 0 := by
    apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hV hB).1
    rw [F.map_comp, F.map_zero, hp, ← Category.assoc, hi', ← Category.assoc, w, zero_comp]
  have : Epi p := by
    apply Preadditive.epi_of_isZero_cokernel
    apply isZero_cokernel_of_normalChart_epi hA hB
    rw [hp]
    infer_instance
  let K := kernel p
  have toStacks : ∀ {M : X.Modules},
      SheafOfModules.isFiniteLocallyFree X.ringCatSheaf M →
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M := by
    intro M hM
    obtain ⟨q, hq, hqft⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (M := M)).mp hM
    exact ⟨q, hq, hqft⟩
  have hKStacks : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree K :=
    Stacks.ProjectiveBundleSplitting.isFiniteLocallyFree_kernel_of_epi p
      (inferInstance : Epi p) (toStacks hA) (toStacks hB)
  have hKTau : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf K := by
    obtain ⟨q, hq, hqft⟩ := hKStacks.exists_isFiniteLocallyFreeData
    exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (M := K)).mpr ⟨q, hq, hqft⟩
  have hk : (F.map (kernel.ι p) ≫ eA.hom) ≫ b = 0 := by
    rw [Category.assoc, ← hp', ← Category.assoc, ← F.map_comp, kernel.condition,
      F.map_zero, zero_comp]
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hs.fIsKernel (F.map (kernel.ι p) ≫ eA.hom) hk
  have hl' : l ≫ a = F.map (kernel.ι p) ≫ eA.hom := hl
  obtain ⟨j, hj⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hKTau hV).2 l
  have hji : j ≫ i = kernel.ι p := by
    apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hKTau hA).1
    apply (cancel_mono eA.hom).mp
    rw [F.map_comp, Category.assoc, hi', hj, hl']
  have hij : kernel.lift p i z ≫ j = 𝟙 V := by
    apply (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hV hV).1
    apply (cancel_mono a).mp
    rw [F.map_id, Category.id_comp, ← hi', ← Category.assoc, ← F.map_comp,
      Category.assoc, hji, kernel.lift_ι]
  have hsec : j ≫ kernel.lift p i z = 𝟙 (kernel p) := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, kernel.lift_ι, hji, Category.id_comp]
  refine ⟨i, p, z, ShortComplex.ShortExact.mk' ?_ ?_ inferInstance, hi', hp'⟩
  · exact (ShortComplex.exact_iff_epi_kernel_lift _).mpr (epi_of_epi_fac hsec)
  · have : Mono (kernel.lift p i z) := mono_of_mono_fac hij
    change Mono i
    rw [← kernel.lift_ι p i z]
    infer_instance

end HodgeAtoms.Stack

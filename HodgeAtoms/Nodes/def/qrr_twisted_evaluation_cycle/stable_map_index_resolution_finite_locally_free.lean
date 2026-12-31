module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_resolution_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.normal_chart_etale_module_preserves_monomorphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelLocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- If the étale realization of a morphism between finite locally free modules on a scheme is an
epimorphism, then its cokernel on the scheme is zero. -/
theorem isZero_cokernel_of_normalChart_epi {T : Scheme.{0}}
    {MA MB : T.Modules}
    (hMA : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf MA)
    (hMB : SheafOfModules.isFiniteLocallyFree T.ringCatSheaf MB)
    {f : MA ⟶ MB}
    (hf : Epi ((normalChartEtaleModule T).map f)) :
    IsZero (cokernel f) := by
  classical
  let φ := etaleZariskiRingedToposMorphism T
  let L := nativeZariskiModuleLift T
  have hLex := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact T
  haveI : L.Additive := hLex.1
  haveI : PreservesFiniteLimits L := hLex.2.1
  haveI : PreservesFiniteColimits L := hLex.2.2
  haveI : PreservesFiniteColimits (Sheaf.modulePullback.{1}
      (zariskiLiftedCommRingSheaf.{0, 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ) := by
    have h := Adjunction.leftAdjoint_preservesColimits
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism T))
    infer_instance
  haveI : (Sheaf.modulePullback.{1}
      (zariskiLiftedCommRingSheaf.{0, 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ).Additive := by
    have : (Sheaf.modulePullback.{1}
        (zariskiLiftedCommRingSheaf.{0, 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    have h := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (Sheaf.modulePullback.{1}
        (zariskiLiftedCommRingSheaf.{0, 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ)
    exact Functor.additive_of_preservesBinaryBiproducts _
  haveI : (normalChartEtaleModule T).Additive := inferInstance
  haveI : PreservesFiniteColimits (normalChartEtaleModule T) := inferInstance
  let Q := cokernel f
  have hQqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1) (L.obj Q) :=
    nativeZariskiModuleLift_cokernel_isQuasicoherent
      (M' := ⟨MA, hMA⟩) (M := ⟨MB, hMB⟩) f
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
    (etaleZariskiRingedToposMorphism T)
  have hUnitQ : IsIso (adj.unit.app (L.obj Q)) :=
    (etaleZariskiQcEquivalenceData T).1 (L.obj Q) hQqc
  have hFQzero : IsZero ((normalChartEtaleModule T).obj Q) := by
    let c : CokernelCofork f := CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
    have hc : IsColimit c := cokernelIsCokernel f
    haveI : Epi ((normalChartEtaleModule T).map f) := hf
    have hcF : IsColimit (c.map (normalChartEtaleModule T)) :=
      c.mapIsColimit hc (normalChartEtaleModule T)
    exact CokernelCofork.IsColimit.isZero_of_epi hcF
  have hGzero : IsZero ((Sheaf.moduleDirectImage
      (etaleZariskiRingedToposMorphism T)).obj ((normalChartEtaleModule T).obj Q)) := by
    haveI : (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).Additive :=
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism T)).right_adjoint_additive
    exact Functor.map_isZero _ hFQzero
  have hLQzero : IsZero (L.obj Q) :=
    IsZero.of_iso hGzero (asIso (adj.unit.app (L.obj Q)))
  have hfaith := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful T).2
  have hmapEq : L.map (𝟙 Q) = L.map (0 : Q ⟶ Q) := by
    have h1 : L.map (𝟙 Q) = 𝟙 (L.obj Q) := L.map_id Q
    have h0 : L.map (0 : Q ⟶ Q) = 0 := L.map_zero Q Q
    rw [h1, h0]
    exact (CategoryTheory.Limits.IsZero.iff_id_eq_zero (L.obj Q)).mp hLQzero
  have hid : (𝟙 Q) = (0 : Q ⟶ Q) := hfaith.map_injective hmapEq
  exact (CategoryTheory.Limits.IsZero.iff_id_eq_zero Q).mpr hid

/-- The first term of a two-term resolution of the index is finite locally free on the small
étale site of `Y`. -/
theorem isFiniteLocallyFree_of_stableMapIndexResolution
    (U : StableMapUniversalCurve Y n β) (V : ModEt[schemeStack Y.scheme])
    (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V) :
    SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V := by
  classical
  let X : Scheme.{0} := Y.scheme
  -- Scheme models of the two middle terms.
  obtain ⟨MA, hMA, ⟨eA⟩⟩ :=
    exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree X R.A R.finiteLocallyFree_A
  obtain ⟨MB, hMB, ⟨eB⟩⟩ :=
    exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree X R.B R.finiteLocallyFree_B
  let F := normalChartEtaleModule X
  let fbar : F.obj MA ⟶ F.obj MB := eA.hom ≫ R.b ≫ eB.inv
  haveI : (nativeZariskiModuleLift X).Additive :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).1
  haveI : PreservesFiniteLimits (nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.1
  haveI : PreservesFiniteColimits (nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.2
  haveI : PreservesFiniteColimits (Sheaf.modulePullback.{1}
      (zariskiLiftedCommRingSheaf.{0, 1} X).1
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism X)) := by
    have h := Adjunction.leftAdjoint_preservesColimits
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X))
    infer_instance
  haveI : (Sheaf.modulePullback.{1}
      (zariskiLiftedCommRingSheaf.{0, 1} X).1
      (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism X)).Additive := by
    have : (Sheaf.modulePullback.{1}
        (zariskiLiftedCommRingSheaf.{0, 1} X).1
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism X)).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    have h := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (Sheaf.modulePullback.{1}
        (zariskiLiftedCommRingSheaf.{0, 1} X).1
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism X))
    exact Functor.additive_of_preservesBinaryBiproducts _
  haveI : F.Additive := inferInstance
  haveI : PreservesFiniteColimits F := inferInstance
  haveI : F.PreservesMonomorphisms := normalChartEtaleModule_preservesMonomorphisms X
  haveI : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  haveI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  haveI : Epi R.b := R.shortExact.epi_g
  haveI : Epi fbar := by
    dsimp only [fbar]
    infer_instance
  obtain ⟨f, hf_map⟩ :=
    (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hMA hMB).2 fbar
  have hQzero : IsZero (cokernel f) := by
    apply isZero_cokernel_of_normalChart_epi hMA hMB
    rw [hf_map]
    infer_instance
  haveI : Epi f := CategoryTheory.Preadditive.epi_of_isZero_cokernel f hQzero
  -- The scheme kernel is finite locally free.
  let K := kernel f
  have toStacks : ∀ {M : X.Modules},
      SheafOfModules.isFiniteLocallyFree X.ringCatSheaf M →
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M := by
    intro M hM
    obtain ⟨q, hq, hqft⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (M := M)).mp hM
    exact ⟨q, hq, hqft⟩
  have hKStacks : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree K :=
    Stacks.ProjectiveBundleSplitting.isFiniteLocallyFree_kernel_of_epi f
      (inferInstance : Epi f) (toStacks hMA) (toStacks hMB)
  have hKTau : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf K := by
    obtain ⟨q, hq, hqft⟩ := hKStacks.exists_isFiniteLocallyFreeData
    exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (M := K)).mpr ⟨q, hq, hqft⟩
  -- Compare the kernel of `fbar` with the two descriptions of the first term.
  let w1 : (R.a ≫ eA.inv) ≫ fbar = 0 := by
    dsimp only [fbar]
    calc
      (R.a ≫ eA.inv) ≫ (eA.hom ≫ R.b ≫ eB.inv)
          = R.a ≫ (eA.inv ≫ eA.hom) ≫ R.b ≫ eB.inv := by
              simp only [Category.assoc]
      _ = R.a ≫ 𝟙 R.A ≫ R.b ≫ eB.inv := by rw [Iso.inv_hom_id]
      _ = (R.a ≫ R.b) ≫ eB.inv := by simp only [Category.id_comp, Category.assoc]
      _ = 0 := by rw [R.w, zero_comp]
  let kf1 : KernelFork fbar := KernelFork.ofι (R.a ≫ eA.inv) w1
  haveI hRa_mono : Mono R.a := R.shortExact.mono_f
  have h1 : IsLimit kf1 := by
    refine KernelFork.IsLimit.ofι' (R.a ≫ eA.inv) w1 ?_
    intro W k hk
    have hkbig : k ≫ (eA.hom ≫ R.b ≫ eB.inv) = 0 := by
      simpa only [fbar] using hk
    have hkmid : (k ≫ eA.hom) ≫ R.b = 0 := by
      have := congrArg (fun m => m ≫ eB.hom) hkbig
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using this
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' R.shortExact.fIsKernel (k ≫ eA.hom) hkmid
    refine ⟨l, ?_⟩
    have hl' : l ≫ R.a = k ≫ eA.hom := hl
    rw [← Category.assoc, hl', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let w2 : (F.map (kernel.ι f)) ≫ fbar = 0 := by
    rw [← hf_map]
    rw [← F.map_comp, kernel.condition f]
    exact F.map_zero _ _
  let kf2 : KernelFork fbar := KernelFork.ofι (F.map (kernel.ι f)) w2
  have h2 : IsLimit kf2 := by
    let c : KernelFork f := KernelFork.ofι (kernel.ι f) (kernel.condition f)
    have hc : IsLimit c := kernelIsKernel f
    have hmap : IsLimit (c.map F) := KernelFork.mapIsLimit c hc F
    refine KernelFork.IsLimit.ofι' (F.map (kernel.ι f)) w2 ?_
    intro W k hk
    have hk' : k ≫ F.map f = 0 := by
      rw [← hf_map] at hk
      exact hk
    exact KernelFork.IsLimit.lift' hmap k hk'
  let eK : V ≅ F.obj K := IsLimit.conePointUniqueUpToIso h1 h2
  -- `F.obj K` is finite locally free, hence so is `V`.
  have hFK : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack X]) (F.obj K) :=
    zariskiEtaleModule_isFiniteLocallyFree X ⟨K, hKTau⟩
  haveI := HodgeAtoms.Stack.etaleSite_hasPullbacks (schemeStack X).toSchPseudofunctor
  haveI := HodgeAtoms.Stack.etaleSite_hasBinaryProducts (schemeStack X) (schemeStack_isDeligneMumford X)
  have hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack X]) V := by
    obtain ⟨q, hq, hqft⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (M := F.obj K)).mp hFK
    exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (M := V)).mpr ⟨q.ofIsIso eK.symm.hom, inferInstance, inferInstance⟩
  exact hV

end HodgeAtoms.Stack

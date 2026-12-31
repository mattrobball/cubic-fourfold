module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.conormal_sheaf.kernel_unit_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- For every scheme `X` and ideal-sheaf datum `I` on `X`, the kernel object in
`X.Modules` of the unit component at `𝒪_X` for the adjunction
`Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι` is isomorphic to `I.toModules` by an
isomorphism whose composite with the ideal inclusion is the kernel inclusion. This compatibility
specifies the canonical identification, with no additional hypotheses on `X` or `I`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.conormal_sheaf_ideal_pullback.conormal_adjunction_kernel_identification"]
theorem HodgeAtoms.conormal_adjunction_kernel_identification
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    Nonempty {e : kernel ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
      (SheafOfModules.unit X.ringCatSheaf)) ≅ I.toModules //
      e.hom ≫ Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage
        (show (Scheme.Modules.toPresheafOfModules X).obj I.toModules ⟶
          (Scheme.Modules.toPresheafOfModules X).obj
            (SheafOfModules.unit X.ringCatSheaf) from I.toSubmodule.ι) =
        kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
          (SheafOfModules.unit X.ringCatSheaf))} := by
  have hkernelSections : ∀ U : X.affineOpens,
      RingHom.ker (I.subschemeι.app U).hom = I.ideal U := by
    intro U
    exact I.ker_subschemeι_app U
  let idealInclusion : I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf :=
    Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
  let K : X.IdealSheafData := I.subschemeι.ker
  let η := (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
    (SheafOfModules.unit X.ringCatSheaf)
  have η_comp : η ≫ (Scheme.Modules.pushforward I.subschemeι).map
      (Scheme.Modules.pullbackObjUnitIso I.subschemeι).hom =
      SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom := by
    rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
      Adjunction.homEquiv_unit]
    rfl
  have hmem : ∀ (U : X.Opens) (s : Γ(I.toModules, U)),
      Scheme.Modules.Hom.app idealInclusion U s ∈ I.sections U := by
    intro U s
    apply I.mem_sections_of_forall_affineOpens
    intro V i
    change X.presheaf.map i.op ((s : I.toSubmodule.obj (Opposite.op U)).1) ∈ I.ideal V
    exact (s : I.toSubmodule.obj (Opposite.op U)).2 V i.le
  have hmemKer : ∀ (U : X.Opens) (s : Γ(I.toModules, U)),
      Scheme.Modules.Hom.app idealInclusion U s ∈ (K).sections U := by
    intro U s
    simpa only [K, Scheme.IdealSheafData.ker_subschemeι] using hmem U s
  have sheafι_comp : (K).sheafι ≫ η = 0 := by
    rw [← cancel_mono ((Scheme.Modules.pushforward I.subschemeι).map
      (Scheme.Modules.pullbackObjUnitIso I.subschemeι).hom), zero_comp]
    erw [Category.assoc, η_comp]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext U
    ext t
    have ht := (K).sheafι_app_mem U.unop t
    exact (Scheme.Hom.mem_ker_sections_iff I.subschemeι).1 ht
  have hzero : idealInclusion ≫ η = 0 := by
    calc
      idealInclusion ≫ η =
          ((K).sheafLift idealInclusion hmemKer ≫
            (K).sheafι) ≫ η := by
        rw [(K).sheafLift_ι idealInclusion hmemKer]
      _ = (K).sheafLift idealInclusion hmemKer ≫
          ((K).sheafι ≫ η) := Category.assoc _ _ _
      _ = 0 := by rw [sheafι_comp, comp_zero]
  have ι_mem : ∀ (U : X.Opens) (s : Γ(kernel η, U)),
      Scheme.Modules.Hom.app (kernel.ι η) U s ∈ (K).sections U := by
    have h : kernel.ι η ≫ η ≫ (Scheme.Modules.pushforward I.subschemeι).map
        (Scheme.Modules.pullbackObjUnitIso I.subschemeι).hom = 0 := by
      rw [kernel.condition_assoc, zero_comp]
    erw [η_comp] at h
    intro U s
    apply (Scheme.Hom.mem_ker_sections_iff I.subschemeι).2
    have h2 := congrArg (fun f => Scheme.Modules.Hom.app f U s) h
    exact h2
  let kernelToKernelSheaf : kernel η ≅ K.sheaf :=
    { hom := K.sheafLift (kernel.ι η) ι_mem
      inv := kernel.lift η K.sheafι sheafι_comp
      hom_inv_id := by
        rw [← cancel_mono (kernel.ι η), Category.assoc, kernel.lift_ι,
          K.sheafLift_ι, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono K.sheafι]
        erw [Category.assoc, K.sheafLift_ι, kernel.lift_ι, Category.id_comp] }
  have hKmemI : ∀ (U : X.Opens) (s : Γ(K.sheaf, U)),
      Scheme.Modules.Hom.app K.sheafι U s ∈ I.sections U := by
    intro U s
    simpa only [K, Scheme.IdealSheafData.ker_subschemeι] using K.sheafι_app_mem U s
  have hImemK : ∀ (U : X.Opens) (s : Γ(I.sheaf, U)),
      Scheme.Modules.Hom.app I.sheafι U s ∈ K.sections U := by
    intro U s
    simpa only [K, Scheme.IdealSheafData.ker_subschemeι] using I.sheafι_app_mem U s
  let kernelIdealToISheaf : K.sheaf ≅ I.sheaf :=
    { hom := I.sheafLift K.sheafι hKmemI
      inv := K.sheafLift I.sheafι hImemK
      hom_inv_id := by
        apply (cancel_mono K.sheafι).1
        calc
          (I.sheafLift K.sheafι hKmemI ≫ K.sheafLift I.sheafι hImemK) ≫ K.sheafι =
              I.sheafLift K.sheafι hKmemI ≫
                (K.sheafLift I.sheafι hImemK ≫ K.sheafι) := Category.assoc _ _ _
          _ = I.sheafLift K.sheafι hKmemI ≫ I.sheafι := by rw [K.sheafLift_ι]
          _ = K.sheafι := by rw [I.sheafLift_ι]
          _ = (𝟙 K.sheaf) ≫ K.sheafι := (Category.id_comp _).symm
      inv_hom_id := by
        rw [← cancel_mono I.sheafι]
        erw [Category.assoc, I.sheafLift_ι, K.sheafLift_ι, Category.id_comp] }
  have hkernelιK : kernelToKernelSheaf.hom ≫ K.sheafι = kernel.ι η := by
    change K.sheafLift (kernel.ι η) ι_mem ≫ K.sheafι = _
    exact K.sheafLift_ι (kernel.ι η) ι_mem
  have hkernelIdealι : kernelIdealToISheaf.hom ≫ I.sheafι = K.sheafι := by
    change I.sheafLift K.sheafι hKmemI ≫ I.sheafι = _
    exact I.sheafLift_ι K.sheafι hKmemI
  let kernelToISheaf : kernel η ≅ I.sheaf := kernelToKernelSheaf ≪≫ kernelIdealToISheaf
  let kernelToModules : kernel η ≅ I.toModules :=
    kernelToISheaf ≪≫ HodgeAtoms.sheafToModulesIso I
  have hsheafIncl : (HodgeAtoms.sheafToModulesIso I).hom ≫ idealInclusion = I.sheafι := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  have hcompat : kernelToModules.hom ≫ idealInclusion = kernel.ι η := by
    calc
      kernelToModules.hom ≫ idealInclusion =
          kernelToISheaf.hom ≫
            ((HodgeAtoms.sheafToModulesIso I).hom ≫ idealInclusion) := Category.assoc _ _ _
      _ = kernelToISheaf.hom ≫ I.sheafι := by rw [hsheafIncl]
      _ = kernel.ι η := by
        calc
          kernelToISheaf.hom ≫ I.sheafι =
              kernelToKernelSheaf.hom ≫ (kernelIdealToISheaf.hom ≫ I.sheafι) :=
                Category.assoc _ _ _
          _ = kernelToKernelSheaf.hom ≫ K.sheafι := by rw [hkernelIdealι]
          _ = kernel.ι η := hkernelιK
  let idealToKernel := kernel.lift _ idealInclusion hzero
  letI : Mono idealInclusion := by
    dsimp [idealInclusion]
    exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
      (inferInstanceAs (Mono I.toSubmodule.ι))
  refine ⟨⟨{
    hom := kernelToModules.hom
    inv := idealToKernel
    hom_inv_id := by
      apply (cancel_mono (kernel.ι η)).1
      calc
        (kernelToModules.hom ≫ idealToKernel) ≫ kernel.ι η =
            kernelToModules.hom ≫ idealInclusion := by rw [Category.assoc, kernel.lift_ι]
        _ = kernel.ι η := hcompat
        _ = (𝟙 (kernel η)) ≫ kernel.ι η := by simp
    inv_hom_id := by
      apply (cancel_mono idealInclusion).1
      calc
        (idealToKernel ≫ kernelToModules.hom) ≫ idealInclusion =
            idealToKernel ≫ (kernelToModules.hom ≫ idealInclusion) := Category.assoc _ _ _
        _ = idealToKernel ≫ kernel.ι η := by rw [hcompat]
        _ = idealInclusion := kernel.lift_ι _ _ _
        _ = (𝟙 I.toModules) ≫ idealInclusion := (Category.id_comp _).symm
  }, ?_⟩⟩
  exact hcompat

/-- For an ideal sheaf `I` on a scheme `X` with closed subscheme `i : Z = V(I) ⟶ X`, the conormal
sheaf of `i` is the pullback `i^* I` of the ideal sheaf `I` (as an `𝒪_X`-module): the kernel of
`𝒪_X → i_* i^* 𝒪_X = i_* 𝒪_Z` is `I`, so `C_{Z/X} = i^* I = I/I²` (Stacks, Tag 01R1). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.conormal_sheaf_ideal_pullback"]
theorem HodgeAtoms.conormal_sheaf_ideal_pullback
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    Nonempty ((Scheme.Hom.conormal I.subschemeι).obj ≅
      (Scheme.Modules.pullback I.subschemeι).obj I.toModules) := by
  have hkernel := HodgeAtoms.conormal_adjunction_kernel_identification I
  exact ⟨HodgeAtoms.conormalSheafKernelUnitIso I.subschemeι ≪≫
    (Scheme.Modules.pullback I.subschemeι).mapIso hkernel.some.1⟩

end

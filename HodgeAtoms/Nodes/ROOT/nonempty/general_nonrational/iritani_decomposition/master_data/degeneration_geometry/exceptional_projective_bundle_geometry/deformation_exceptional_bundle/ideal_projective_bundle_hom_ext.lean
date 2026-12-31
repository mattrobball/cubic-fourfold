module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- Over a scheme where the inverse image of the centre is an effective Cartier
divisor, there is at most one lift to the separated projective bundle of the ideal.
Off the centre this bundle is the projectivization of the structure sheaf. -/
@[blueprint "HodgeAtoms.idealProjectiveBundle_hom_ext"]
theorem HodgeAtoms.idealProjectiveBundle_hom_ext
    {X Y : Scheme.{u}} (K : Y.IdealSheafData) [K.toModules.IsQuasicoherent]
    [IsSeparated K.toModules.projectiveBundleπ]
    (π : X ⟶ Y) (hπ : (K.comap π).IsEffectiveCartier)
    (f g : X ⟶ K.toModules.projectiveBundle)
    (hf : f ≫ K.toModules.projectiveBundleπ = π)
    (hg : g ≫ K.toModules.projectiveBundleπ = π) : f = g := by
  let U : Y.Opens := K.support.compl
  let V : X.Opens := (K.comap π).support.compl
  have hv : V ≤ π ⁻¹ᵁ U := by
    unfold V
    rw [Scheme.IdealSheafData.support_comap]
    exact le_rfl
  have : IsSchemeTheoreticallyDominant V.ι := hπ.isSchemeTheoreticallyDominant_support_compl_ι
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant V.ι K.toModules.projectiveBundleπ
    (hf.trans hg.symm) ?_
  have htop : K.comap U.ι = ⊤ :=
    (K.comap_eq_top_iff U.ι).mpr (Scheme.Opens.ι_preimage_self U)
  have : IsIso (K.comap U.ι).sheafι := by rw [htop]; infer_instance
  let e := asIso (K.comap U.ι).sheafι
  let t := e.symm ≪≫ (asIso (K.pullbackSheafHom U.ι)).symm ≪≫
    (Scheme.Modules.pullback U.ι).mapIso (HodgeAtoms.sheafToModulesIso K)
  obtain ⟨hqc, eBC, he⟩ := HodgeAtoms.projective_bundle_base_change U.ι K.toModules
    (SheafOfModules.unit (U : Scheme).ringCatSheaf) t
  obtain ⟨hqc', hiso⟩ := structure_sheaf_projective_bundle_projection_is_iso (U : Scheme)
  have hpb : IsIso (pullback.snd K.toModules.projectiveBundleπ U.ι) := by
    have : IsIso (eBC.hom ≫ pullback.snd K.toModules.projectiveBundleπ U.ι) := by
      rw [he]; exact hiso
    exact IsIso.of_isIso_comp_left eBC.hom _
  let r := π.resLE U V hv
  have hr : r ≫ U.ι = V.ι ≫ π := π.resLE_comp_ι hv
  let a := pullback.lift (V.ι ≫ f) r (by rw [Category.assoc, hf, hr] :
      (V.ι ≫ f) ≫ K.toModules.projectiveBundleπ = r ≫ U.ι)
  let b := pullback.lift (V.ι ≫ g) r (by rw [Category.assoc, hg, hr] :
      (V.ι ≫ g) ≫ K.toModules.projectiveBundleπ = r ≫ U.ι)
  have hab : a = b := by
    apply (cancel_mono (pullback.snd K.toModules.projectiveBundleπ U.ι)).mp
    simp only [a, b, pullback.lift_snd]
  simpa only [a, b, pullback.lift_fst] using
    congrArg (fun m => m ≫ pullback.fst K.toModules.projectiveBundleπ U.ι) hab

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A trivialisation of a sheaf on the spectrum of a field gives a basis of its global sections
over the field, for the action through the identity structure morphism. -/
private theorem exists_basis_globalSections (K : Type) [Field K] (r : ℕ)
    (F : (Spec (.of K)).Modules) (e : F ≅ SheafOfModules.free (ULift.{0} (Fin r))) :
    letI : (Spec (.of K)).Over (Spec (.of K)) := ⟨𝟙 _⟩
    Nonempty (Module.Basis (Fin r) K Γ(F, ⊤)) := by
  let _ : (Spec (.of K)).Over (Spec (.of K)) := ⟨𝟙 _⟩
  let T : Scheme.{0} := Spec (.of K)
  let eRing : K ≃+* Γ(T, ⊤) := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have hscal : ∀ (c : Γ(T, ⊤)) (x : Γ(F, ⊤)), eRing.symm c • x = c • x := by
    intro c x
    obtain ⟨k, rfl⟩ := eRing.surjective c
    rw [RingEquiv.symm_apply_apply]
    have h1 : Scheme.Modules.baseRingToGlobalSections K T k = eRing k := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      change (𝟙 T : T ⟶ T).appTop _ = _
      rw [Scheme.Hom.id_appTop]
      rfl
    exact congrArg (fun s : Γ(T, ⊤) => s • x) h1
  let ev := SheafOfModules.evaluation T.ringCatSheaf (op ⊤)
  let b0 : Module.Basis (ULift.{0} (Fin r)) Γ(T, ⊤)
      (ev.obj (SheafOfModules.free (R := T.ringCatSheaf) (ULift.{0} (Fin r)))) :=
    TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (ULift.{0} (Fin r)) (op ⊤)
  let eΓ : ev.obj F ≃ₗ[Γ(T, ⊤)]
      ev.obj (SheafOfModules.free (R := T.ringCatSheaf) (ULift.{0} (Fin r))) :=
    (ev.mapIso e).toLinearEquiv
  let b1' : Module.Basis (ULift.{0} (Fin r)) Γ(T, ⊤) (ev.obj F) := b0.map eΓ.symm
  let b1 : Module.Basis (ULift.{0} (Fin r)) Γ(T, ⊤) Γ(F, ⊤) := b1'
  exact ⟨(b1.mapCoeffs eRing.symm hscal).reindex Equiv.ulift⟩

/-- Pulling back along an isomorphism after its inverse gives back the sheaf. -/
private theorem nonempty_pullback_hom_inv {A B : Scheme.{0}} (Φ : A ≅ B) (M : A.Modules) :
    Nonempty ((Scheme.Modules.pullback Φ.hom).obj ((Scheme.Modules.pullback Φ.inv).obj M) ≅ M) :=
  ⟨(Scheme.Modules.pullbackComp Φ.hom Φ.inv).app M ≪≫
    (Scheme.Modules.pullbackCongr Φ.hom_inv_id).app M ≪≫ (Scheme.Modules.pullbackId A).app M⟩

/-- The projective bundle of a trivialised sheaf of rank `r` on the spectrum of a field is the
standard projective space `Proj K[X₁, …, X_r]` over the field, and the isomorphism matches the
line bundles `𝒪(1)`. -/
theorem exists_projectiveBundle_coordinateIso (K : Type) [Field K] (r : ℕ)
    (F : (Spec (.of K)).Modules) [F.IsQuasicoherent]
    (e : F ≅ SheafOfModules.free (ULift.{0} (Fin r))) :
    ∃ Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin r) K) ≅ F.projectiveBundle,
      Φ.hom ≫ F.projectiveBundleπ =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) K) ∧
      Nonempty ((Scheme.Modules.pullback Φ.hom).obj
          (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) := by
  let _ : (Spec (.of K)).Over (Spec (.of K)) := ⟨𝟙 _⟩
  obtain ⟨b⟩ := exists_basis_globalSections K r F e
  let β : F ≅ (Scheme.Modules.pushforward (Spec (.of K) ↘ Spec (.of K))).obj F :=
    (Scheme.Modules.pushforwardId (Spec (.of K))).symm.app F
  obtain ⟨Φ, hΦ, τ, -⟩ := freeBundleFibreIso K r F F β b
  let iso := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
    (⟨F, inferInstance⟩ : QuasicoherentSheaf (Spec (.of K)))
  have hiso := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase
    (⟨F, inferInstance⟩ : QuasicoherentSheaf (Spec (.of K)))
  refine ⟨Φ ≪≫ iso.symm, ?_, ?_⟩
  · rw [Proj.toSpecCoeff_def]
    refine Eq.trans ?_ hΦ
    change (Φ.hom ≫ iso.inv) ≫ F.projectiveBundleπ = _
    refine (Category.assoc _ _ _).trans (congrArg (fun f => Φ.hom ≫ f) ?_)
    refine Eq.trans ?_ (ProjectiveBundles.projectiveBundle.projection_def _ _).symm
    exact (Iso.inv_comp_eq iso).mpr hiso.symm
  · let T1 := (ProjectiveBundles.projectiveBundle.twistingSheaf (Spec (.of K)) F 1).obj
    have hO1 : (HodgeAtoms.Stack.schemeTautologicalO1
        (⟨F, inferInstance⟩ : QuasicoherentSheaf (Spec (.of K)))).obj =
          (Scheme.Modules.pullback iso.hom).obj T1 :=
      InvertibleSheaf.pullback_obj_obj _ _
    rw [hO1]
    obtain ⟨u⟩ := nonempty_pullback_hom_inv iso.symm T1
    obtain ⟨v⟩ := nonempty_pullback_hom_inv Φ
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1)
    exact ⟨(Scheme.Modules.pullbackComp Φ.hom iso.inv).symm.app _ ≪≫
      (Scheme.Modules.pullback Φ.hom).mapIso u ≪≫
      (Scheme.Modules.pullback Φ.hom).mapIso τ.symm ≪≫ v⟩

end HodgeAtoms

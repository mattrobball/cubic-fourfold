module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler.projectivization_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric.native_kahler_pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Step 2 of the ample-class Kähler representative: given the holomorphic projective immersion
from step 1, the normalized Fubini–Study Kähler form on projective space and its pullback along `f`
are smooth real-valued two-forms, Kähler for their respective complex structures, and satisfy the
pointwise pullback formula. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.pullback_kahler_metric"]
theorem ampleClassPullbackKahlerMetric
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (N : ℕ) (hN : 2 ≤ N)
    (hY : «def.projective_variety» Y.left Y.hom)
    [ConnectedSpace Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A)
    (n : ℕ) (f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n)
    (hf : MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) f)
    (himm : Manifold.IsImmersion 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f) :
    ∃ (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n))
      (g : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y)),
      G.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace n)) ∧
      g.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexPoint Y)) ∧
      IsNormalizedFubiniStudyMetric G ∧
      ∀ (x : ComplexPoint Y) (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin N → ℂ) x),
        g.val x v =
        G.val (f x) (fun i => mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin n → ℂ) f x (v i)) := by
  have : IsManifold 𝓘(ℝ, Fin N → ℂ) 1 (ComplexPoint Y) :=
    IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  let e : TauCeti.ComplexProjectiveSpace n ≃ₘ^ω⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯
      Projectivization ℂ (Fin (n + 1) → ℂ) :=
    ⟨(TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n).toEquiv,
      (complexPointsKahler_projectivizationHolomorphic n).1,
      (complexPointsKahler_projectivizationHolomorphic n).2⟩
  let ω₀ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    (Real.pi)⁻¹ • SymplecticGeometry.fubiniStudyForm n
  have hω₀ : ω₀.IsKahler
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
        (Projectivization ℂ (Fin (n + 1) → ℂ))) := by
    have hK := SymplecticGeometry.isKahler_fubiniStudyForm (n := n)
    have hpos : (0 : ℝ) < (Real.pi)⁻¹ := inv_pos.mpr Real.pi_pos
    apply TauCeti.SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    refine ⟨hK.isClosed.smul (Real.pi)⁻¹, ⟨?_, ?_⟩⟩
    · apply TauCeti.SmoothTwoForm.invariant_iff.2
      intro x v w
      simp only [ω₀, TauCeti.SmoothForm.eval₂_smul, hK.compatible.invariant.apply x v w]
    · apply TauCeti.SmoothTwoForm.tames_iff.2
      intro x v hv
      dsimp only [ω₀]
      rw [TauCeti.SmoothForm.eval₂_smul, smul_eq_mul]
      exact mul_pos hpos (TauCeti.SmoothTwoForm.tames_iff.1 hK.compatible.tames x v hv)
  have he_hol : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n) :=
    e.contMDiff.mdifferentiable (by simp)
  have he_inj : ∀ x : TauCeti.ComplexProjectiveSpace n,
      Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n) x) :=
    fun x => (e.mfderiv_diffeomorph_comp_injective_iff (by simp) (f := id)).2
      (by simpa using Function.injective_id)
  have hσ := nativeKahlerFormPullbackImmersion
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n) he_hol he_inj ω₀ hω₀
  have he_smooth : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (he_hol.contMDiff : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) _).restrictScalars ℝ
  let σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) :=
    TauCeti.SmoothForm.mpullback
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n) he_smooth ω₀
  have hτ := nativeKahlerFormPullbackImmersion f hf (himm.mfderiv_injective (by simp)) σ hσ
  have hf_smooth : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hf.contMDiff : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) f).restrictScalars ℝ
  let τ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y) :=
    TauCeti.SmoothForm.mpullback f hf_smooth σ
  refine ⟨σ, τ, hσ, hτ, ?_, fun x v => TauCeti.SmoothForm.mpullback_apply f hf_smooth σ x v⟩
  unfold IsNormalizedFubiniStudyMetric
  rw [TauCeti.SmoothForm.coe_mpullback]

end HodgeAtoms

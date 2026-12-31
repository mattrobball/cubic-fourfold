module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.embedding
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.ample_class_de_rham_class_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric.native_kahler_pullback

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra
-- The library topology on the projectivization is the one of its charts.
attribute [-instance] ComplexProjectiveSpace.instTopologicalSpace

/-- The Fubini-Study form on the space of lines of `ℂⁿ⁺¹`, normalized so that a line has area one. -/
noncomputable def normalizedFubiniStudyForm (n : ℕ) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  (Real.pi)⁻¹ • SymplecticGeometry.fubiniStudyForm n

/-- The normalized Fubini-Study form is Kähler. -/
theorem isKahler_normalizedFubiniStudyForm (n : ℕ) :
    (normalizedFubiniStudyForm n).IsKahler
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
        (ℙ ℂ (Fin (n + 1) → ℂ))) := by
  have hK := SymplecticGeometry.isKahler_fubiniStudyForm (n := n)
  have hpos : (0 : ℝ) < (Real.pi)⁻¹ := inv_pos.mpr Real.pi_pos
  rw [normalizedFubiniStudyForm]
  refine TauCeti.SmoothTwoForm.isKahler_ofComplexManifold_iff.2 ⟨hK.isClosed.smul (Real.pi)⁻¹, ?_, ?_⟩
  · refine TauCeti.SmoothTwoForm.invariant_iff.2 fun x v w => ?_
    simp only [TauCeti.SmoothForm.eval₂_smul, hK.compatible.invariant.apply x v w]
  · refine TauCeti.SmoothTwoForm.tames_iff.2 fun x v hv => ?_
    rw [TauCeti.SmoothForm.eval₂_smul, smul_eq_mul]
    exact mul_pos hpos (TauCeti.SmoothTwoForm.tames_iff.1 hK.compatible.tames x v hv)

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The map to projective space is holomorphic. -/
theorem mdifferentiable_toProjective :
    MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) F.toProjective :=
  F.isSmoothEmbedding_toProjective.contMDiff.mdifferentiable (by simp)

/-- The map to projective space is smooth over the real numbers. -/
theorem contMDiff_toProjective :
    ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞ F.toProjective := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (F.mdifferentiable_toProjective.contMDiff :
      ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (∞ : ℕ∞ω) F.toProjective).restrictScalars ℝ

/-- The restriction of the normalized Fubini-Study form to a smooth cubic fourfold. -/
@[blueprint "nl_cubic_kahler_form"]
noncomputable def kahlerForm : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) F.Points :=
  TauCeti.SmoothForm.mpullback F.toProjective F.contMDiff_toProjective (normalizedFubiniStudyForm 5)

/-- The restricted Fubini-Study form is Kähler. -/
theorem isKahler_kahlerForm :
    F.kahlerForm.IsKahler
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) :=
  nativeKahlerFormPullbackImmersion F.toProjective F.mdifferentiable_toProjective
    (F.isSmoothEmbedding_toProjective.isImmersion.mfderiv_injective (by simp)) _
    (isKahler_normalizedFubiniStudyForm 5)

/-- The restricted Fubini-Study form as a closed form. -/
noncomputable def closedKahlerForm :
    TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 2 :=
  ⟨F.kahlerForm, F.isKahler_kahlerForm.isClosed.mem_closedForms⟩

/-- The class of the restricted Fubini-Study form is the complex image of the first Chern class of
the restriction of `O(1)`. -/
theorem deRhamClass_kahlerForm :
    (deRhamClass (E := Fin 4 → ℂ) F.Points).1 2
        (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.closedKahlerForm) =
      complexCoefficientImage F.hypersurface 4
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback F.inclusion.left).obj
          (standardProjectiveO1 5).2) := by
  let e := TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization 5 ω
  let f : F.Points → TauCeti.ComplexProjectiveSpace 5 :=
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5).symm ∘ F.toProjective
  have he_hol : MDifferentiable 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ)
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5) :=
    (TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization ω).mdifferentiable (by simp)
  have he_inj (x : TauCeti.ComplexProjectiveSpace 5) :
      Function.Injective (mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ)
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5) x) := by
    have h := (e.mfderiv_diffeomorph_comp_injective_iff (by simp) (x := x)
      (f := (id : TauCeti.ComplexProjectiveSpace 5 → TauCeti.ComplexProjectiveSpace 5))).2
      (by rw [mfderiv_id]; exact Function.injective_id)
    rwa [Function.comp_id, TauCeti.ComplexProjectiveSpace.coe_diffeomorphProjectivization] at h
  have hfd : MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) f :=
    ((TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_symm ω).mdifferentiable
      (by simp)).comp F.mdifferentiable_toProjective
  have hef : TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5 ∘ f = F.toProjective :=
    funext fun x => Homeomorph.apply_symm_apply _ _
  have hs : ContMDiff 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (he_hol.contMDiff : ContMDiff 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (∞ : ℕ∞ω) _).restrictScalars ℝ
  let G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 5 → ℂ) (TauCeti.ComplexProjectiveSpace 5) :=
    TauCeti.SmoothForm.mpullback _ hs (normalizedFubiniStudyForm 5)
  have hG := nativeKahlerFormPullbackImmersion
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5) he_hol he_inj _
    (isKahler_normalizedFubiniStudyForm 5)
  have hFS : IsNormalizedFubiniStudyMetric G := by
    unfold IsNormalizedFubiniStudyMetric
    rw [TauCeti.SmoothForm.coe_mpullback, normalizedFubiniStudyForm]
  have hfs : MDifferentiable 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) f :=
    (by simpa only [modelWithCornersSelf_restrictScalars] using
      (hfd.contMDiff : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) (∞ : ℕ∞ω) f).restrictScalars ℝ :
      ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞ f).mdifferentiable (by simp)
  have hval : F.kahlerForm.val = TauCeti.mpullback 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) f G.val := by
    rw [kahlerForm, TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_mpullback, ← hef]
    exact TauCeti.mpullback_comp hfs (hs.mdifferentiable (by simp)) (normalizedFubiniStudyForm 5).val
  have h := ampleClassDeRhamClassEq F.hypersurface 4 5 inferInstance inferInstance inferInstance
    (ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) _) ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback F.inclusion.left).obj
      (standardProjectiveO1 5).2) f 1 F.inclusion (pow_one _).symm
    F.standardProjectiveComplexPointMap_toProjective hfd G hG hFS F.kahlerForm F.isKahler_kahlerForm
    (fun x v => (congrArg (fun η : TauCeti.RoughForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 2 => η x v) hval).trans
      (TauCeti.mpullback_apply _ _ _ _))
    (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.closedKahlerForm)
    (congrArg Subtype.val (TauCeti.closedForms.coe_ofReal 𝓘(ℝ, Fin 4 → ℂ) F.closedKahlerForm))
  refine h.trans ?_
  rw [Nat.cast_one, Int.cast_one, one_smul]

end SmoothCubicEquation

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Identities
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Complexification
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ComplexStructure

public section

open Bundle TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold RealInnerProductSpace

namespace HodgeAtoms

/-- The complex Hodge Laplacian vanishes on Dolbeault-closed forms of type `(p,0)`. -/
@[blueprint "kahler_projected_laplacian_closed_zero"]
theorem kahlerProjectedLaplacian_closedZero
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p l : ℕ)
    (hkl : p + 0 + l = 2 * Module.finrank ℂ E)
    (α : Dolbeault.closedForms E M ℂ p 0) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      hσ.compatible.riemannianBundle
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let o := complexManifoldOrientation E M
    SmoothForm.complexHodgeLaplacian o hkl α.val.val = 0 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    hσ.compatible.riemannianBundle
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let dℂ := complexMextDerivₗ 𝓘(ℝ, E) (M := M)
  let A (j : ℕ) : SmoothForm 𝓘(ℝ, E) M ℝ j →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ (j + 1) :=
    (J.toEndomorphism.realAlternatingDerivation (k := j + 1) ∘ₗ mextDerivₗ 𝓘(ℝ, E) j (F := ℝ)) -
      (mextDerivₗ 𝓘(ℝ, E) j (F := ℝ) ∘ₗ J.toEndomorphism.realAlternatingDerivation (k := j))
  let Aℂ (j : ℕ) := SmoothForm.complexifyₗ (A j)

  -- Identify the complexified derivation commutator using its action on each type.
  have alternatingDerivation_commutator_eq_I_smul_del_sub_delBar (k : ℕ) :
      ((J.toEndomorphism.alternatingDerivation (F := ℂ) (k := k + 1)) ∘ₗ dℂ k) -
        (dℂ k ∘ₗ (J.toEndomorphism.alternatingDerivation (F := ℂ) (k := k))) =
      Complex.I • (J.del - J.delBar) := by
    let D (j : ℕ) : Module.End ℂ (SmoothForm 𝓘(ℝ, E) M ℂ j) :=
      J.toEndomorphism.alternatingDerivation
    apply LinearMap.ext
    intro φ
    refine J.map_eq_of_forall_isOfType
      (f := D (k + 1) ∘ₗ dℂ k - dℂ k ∘ₗ D k)
      (g := Complex.I • (J.del - J.delBar)) ?_ φ
    intro p q _ ψ hψ
    let c : ℂ := (((p : ℂ) - q) * Complex.I)
    let cDel : ℂ := ((((p + 1 : ℕ) : ℂ) - q) * Complex.I)
    let cDelBar : ℂ := (((p : ℂ) - ((q + 1 : ℕ) : ℂ)) * Complex.I)
    have hd : dℂ k ψ = J.del ψ + J.delBar ψ :=
      (complexMextDerivₗ_apply 𝓘(ℝ, E) k ψ).trans
        (SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold ψ)
    have he : D k ψ = c • ψ := (SmoothForm.isOfType_iff.mp hψ).2
    have heDel : D (k + 1) (J.del ψ) = cDel • J.del ψ :=
      (SmoothForm.isOfType_iff.mp hψ.del).2
    have heDelBar : D (k + 1) (J.delBar ψ) = cDelBar • J.delBar ψ :=
      (SmoothForm.isOfType_iff.mp hψ.delBar).2
    have hDel : cDel - c = Complex.I := by
      dsimp only [cDel, c]
      push_cast
      ring
    have hDelBar : cDelBar - c = -Complex.I := by
      dsimp only [cDelBar, c]
      push_cast
      ring
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [hd, map_add, heDel, heDelBar, he, map_smul, hd, smul_add]
    calc
      _ = (cDel • J.del ψ - c • J.del ψ) +
          (cDelBar • J.delBar ψ - c • J.delBar ψ) := by abel
      _ = (cDel - c) • J.del ψ + (cDelBar - c) • J.delBar ψ :=
        congrArg₂ (· + ·) (sub_smul cDel c (J.del ψ)).symm
          (sub_smul cDelBar c (J.delBar ψ)).symm
      _ = _ := by
        rw [hDel, hDelBar, neg_smul Complex.I (J.delBar ψ),
          smul_sub Complex.I (J.del ψ) (J.delBar ψ), sub_eq_add_neg]
  have complexify_realAlternatingDerivation_commutator (k : ℕ) :
      ((J.toEndomorphism.alternatingDerivation (F := ℂ) (k := k + 1)) ∘ₗ dℂ k) -
        (dℂ k ∘ₗ (J.toEndomorphism.alternatingDerivation (F := ℂ) (k := k))) =
      SmoothForm.complexifyₗ
        (((J.toEndomorphism.realAlternatingDerivation (k := k + 1)) ∘ₗ
            mextDerivₗ 𝓘(ℝ, E) k (F := ℝ)) -
          (mextDerivₗ 𝓘(ℝ, E) k (F := ℝ) ∘ₗ
            (J.toEndomorphism.realAlternatingDerivation (k := k)))) := by
    refine (SmoothForm.eq_complexifyₗ_iff _ _).mpr fun α => ?_
    simp only [dℂ, LinearMap.sub_apply, LinearMap.comp_apply, complexMextDerivₗ_apply,
      SmoothForm.mextDerivₗ_mapCoeff, ContMDiffSection.alternatingDerivation_mapCoeff_ofRealCLM,
      map_sub]
  have realAlternatingDerivation_commutator_complexify_eq_I_smul_del_sub_delBar (k : ℕ) :
      SmoothForm.complexifyₗ
        (((J.toEndomorphism.realAlternatingDerivation (k := k + 1)) ∘ₗ
            mextDerivₗ 𝓘(ℝ, E) k (F := ℝ)) -
          (mextDerivₗ 𝓘(ℝ, E) k (F := ℝ) ∘ₗ
            (J.toEndomorphism.realAlternatingDerivation (k := k)))) =
      (Complex.I • (J.del - J.delBar) :
        SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :=
    (complexify_realAlternatingDerivation_commutator k).symm.trans
      (alternatingDerivation_commutator_eq_I_smul_del_sub_delBar k)

  -- The real Lefschetz identities control the commutator with the codifferential.
  have realCommutator_codifferential_anticommute
      {m k l l' : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (hα : k + 1 + l = m) (hdα : k + 1 + 1 + l' = m) :
      (A k) ∘ₗ SmoothForm.codifferential o hα +
        SmoothForm.codifferential o hdα ∘ₗ (A (k + 1)) = 0 := by
    apply LinearMap.ext
    intro α
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    have hAfter : A k (SmoothForm.codifferential o hα α) =
        SmoothForm.codifferential o hdα (σ.lefschetz (SmoothForm.codifferential o hα α)) := by
      cases k with
      | zero =>
        simpa only [A, LinearMap.sub_apply, LinearMap.comp_apply,
          ContMDiffSection.realAlternatingDerivation_fin_zero, map_zero, sub_zero] using
          (σ.codifferential_lefschetz o hJ hσ hg hdα (SmoothForm.codifferential o hα α)).symm
      | succ j =>
        have hprev : j + 1 + (l + 1) = m := by omega
        have hLefschetz :
            σ.lefschetz (SmoothForm.codifferential o hprev (SmoothForm.codifferential o hα α)) -
                SmoothForm.codifferential o hdα (σ.lefschetz (SmoothForm.codifferential o hα α)) =
              -(A (j + 1) (SmoothForm.codifferential o hα α)) := by
          simpa only [A, LinearMap.sub_apply, LinearMap.comp_apply] using
            σ.lefschetz_codifferential_sub o hJ hσ hg hprev (l' := l') (by omega)
              (SmoothForm.codifferential o hα α)
        rw [neg_eq_iff_eq_neg.mp hLefschetz.symm,
          SmoothForm.codifferential_codifferential o hprev hα, map_zero, zero_sub, neg_neg]
    have hBefore : SmoothForm.codifferential o hdα (A (k + 1) α) =
        -SmoothForm.codifferential o hdα (σ.lefschetz (SmoothForm.codifferential o hα α)) := by
      cases l' with
      | zero =>
        have hLefschetz : σ.lefschetz (SmoothForm.codifferential o hα α) = -(A (k + 1) α) := by
          simpa only [A, LinearMap.sub_apply, LinearMap.comp_apply] using
            σ.lefschetz_codifferential_of_lt o hJ hσ hg hα (by omega) α
        rw [neg_eq_iff_eq_neg.mp hLefschetz.symm, map_neg]
      | succ j =>
        have hplus : k + 2 + 1 + j = m := by omega
        have hLefschetz :
            σ.lefschetz (SmoothForm.codifferential o hα α) -
                SmoothForm.codifferential o hplus (σ.lefschetz α) = -(A (k + 1) α) := by
          simpa only [A, LinearMap.sub_apply, LinearMap.comp_apply] using
            σ.lefschetz_codifferential_sub o hJ hσ hg hα hplus α
        rw [neg_eq_iff_eq_neg.mp hLefschetz.symm, map_neg, map_sub,
          SmoothForm.codifferential_codifferential o hdα hplus, sub_zero]
    rw [hAfter, hBefore, add_neg_cancel]
  have complexifiedRealCommutator_codifferential_anticommute
      {m k l l' : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (hα : k + 1 + l = m) (hdα : k + 1 + 1 + l' = m) :
      SmoothForm.complexifyₗ (A k) ∘ₗ
          SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) +
        SmoothForm.complexifyₗ (SmoothForm.codifferential o hdα) ∘ₗ
          SmoothForm.complexifyₗ (A (k + 1)) = 0 := by
    apply LinearMap.ext
    intro α
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [SmoothForm.eq_zero_iff_realPart_imaginaryPart]
    simp only [map_add, SmoothForm.mapCoeff_reCLM_complexifyₗ,
      SmoothForm.mapCoeff_imCLM_complexifyₗ]
    have h := realCommutator_codifferential_anticommute o hJ hσ hg hα hdα
    constructor
    · simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun h (SmoothForm.mapCoeff Complex.reCLM α)
    · simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun h (SmoothForm.mapCoeff Complex.imCLM α)
  have even_orientationDegree_at {m : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (x : M) : Even m := by
    have h := J.even_finrank x
    rwa [← o.card_eq, Fintype.card_fin] at h
  have realCommutator_codifferential_top_eq_zero {m k : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (hα : k + 1 + 0 = m) :
      (A k) ∘ₗ SmoothForm.codifferential o hα = 0 := by
    apply LinearMap.ext
    intro α
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    cases k with
    | zero =>
      have hm : m = 1 := by omega
      apply Subtype.ext
      funext x
      exact (Nat.not_even_one (hm ▸ even_orientationDegree_at o x)).elim
    | succ j =>
      have hprev : j + 1 + 1 = m := by omega
      have hLefschetz :
          σ.lefschetz (SmoothForm.codifferential o hprev (SmoothForm.codifferential o hα α)) =
            -(A (j + 1) (SmoothForm.codifferential o hα α)) := by
        simpa only [A, LinearMap.sub_apply, LinearMap.comp_apply] using
          σ.lefschetz_codifferential_of_lt o hJ hσ hg hprev (by omega)
            (SmoothForm.codifferential o hα α)
      rw [neg_eq_iff_eq_neg.mp hLefschetz.symm,
        SmoothForm.codifferential_codifferential o hprev hα, map_zero, neg_zero]
  have codifferential_realCommutator_functions_eq_zero {m l : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (h : 0 + 1 + l = m) :
      SmoothForm.codifferential o h ∘ₗ (A 0) = 0 := by
    apply LinearMap.ext
    intro α
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    cases l with
    | zero =>
      have hm : m = 1 := by omega
      apply Subtype.ext
      funext x
      exact (Nat.not_even_one (hm ▸ even_orientationDegree_at o x)).elim
    | succ j =>
      have hplus : 1 + 1 + j = m := by omega
      have hLefschetz : A 0 α = SmoothForm.codifferential o hplus (σ.lefschetz α) := by
        simpa only [A, LinearMap.sub_apply, LinearMap.comp_apply,
          ContMDiffSection.realAlternatingDerivation_fin_zero, map_zero, sub_zero] using
          (σ.codifferential_lefschetz o hJ hσ hg hplus α).symm
      rw [hLefschetz, SmoothForm.codifferential_codifferential o h hplus]
  have complexify_zero_form_map {k l : ℕ}
      (f : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l) (hf : f = 0) :
      SmoothForm.complexifyₗ f = 0 := by
    subst f
    apply LinearMap.ext
    intro α
    simp [SmoothForm.complexifyₗ_apply]
  have complexifiedRealCommutator_codifferential_top_eq_zero {m k : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (hα : k + 1 + 0 = m) :
      SmoothForm.complexifyₗ (A k) ∘ₗ
        SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) = 0 := by
    rw [← SmoothForm.complexifyₗ_comp]
    exact complexify_zero_form_map _ (realCommutator_codifferential_top_eq_zero o hJ hσ hg hα)
  have codifferential_complexifiedRealCommutator_functions_eq_zero {m l : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
      (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (h : 0 + 1 + l = m) :
      SmoothForm.complexifyₗ (SmoothForm.codifferential o h) ∘ₗ
        SmoothForm.complexifyₗ (A 0) = 0 := by
    rw [← SmoothForm.complexifyₗ_comp]
    exact complexify_zero_form_map _ (codifferential_realCommutator_functions_eq_zero o hJ hσ hg h)

  -- Express the complex Hodge Laplacian in terms of the commutator and exterior derivative.
  have complexifyExteriorDerivative (k : ℕ) :
      SmoothForm.complexifyₗ (mextDerivₗ 𝓘(ℝ, E) k (M := M) (F := ℝ)) = dℂ k := by
    symm
    apply (SmoothForm.eq_complexifyₗ_iff _ _).mpr
    intro α
    simp only [dℂ, complexMextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff]
  have complexifyFormMap_add {k l : ℕ}
      (f g : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ l) :
      SmoothForm.complexifyₗ (f + g) = SmoothForm.complexifyₗ f + SmoothForm.complexifyₗ g := by
    symm
    apply (SmoothForm.eq_complexifyₗ_iff _ _).mpr
    intro α
    simp only [LinearMap.add_apply, SmoothForm.complexifyₗ_mapCoeff_ofRealCLM, map_add]
  have complexExteriorDerivative_apply {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
      dℂ k α = J.del α + J.delBar α :=
    (complexMextDerivₗ_apply 𝓘(ℝ, E) k α).trans
      (SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold α)
  have complexCommutator_apply {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
      Aℂ k α = Complex.I • (J.del α - J.delBar α) := by
    simpa only [LinearMap.smul_apply, LinearMap.sub_apply] using LinearMap.congr_fun
      (realAlternatingDerivation_commutator_complexify_eq_I_smul_del_sub_delBar k) α
  have complexCommutator_apply_of_delBar_eq_zero {k : ℕ}
      (α : SmoothForm 𝓘(ℝ, E) M ℂ k) (hα : J.delBar α = 0) :
      Aℂ k α = Complex.I • dℂ k α := by
    rw [complexCommutator_apply, complexExteriorDerivative_apply, hα, sub_zero, add_zero]
  have complexExterior_add_I_smul_commutator {k : ℕ}
      (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
      dℂ k α + Complex.I • Aℂ k α = (2 : ℂ) • J.delBar α := by
    rw [complexExteriorDerivative_apply, complexCommutator_apply, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_sub, two_smul]
    abel
  have complexHodgeLaplacian_delBar_closed_positive {m k l : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (hα : k + 1 + l = m) (α : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1))
      (hClosed : J.delBar α = 0) :
      SmoothForm.complexHodgeLaplacian o hα α =
        (2 : ℂ) • J.delBar (SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) α) := by
    have hJ := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold (E := E) (M := M)
    cases l with
    | zero =>
      have hTop : Aℂ k (SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) α) = 0 := by
        simpa only [Aℂ, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun
            (complexifiedRealCommutator_codifferential_top_eq_zero o hJ hσ hg hα) α
      rw [SmoothForm.complexHodgeLaplacian_def, SmoothForm.hodgeLaplacian_add_one_zero_eq_comp,
        SmoothForm.complexifyₗ_comp, complexifyExteriorDerivative, LinearMap.comp_apply]
      simpa only [hTop, smul_zero, add_zero] using
        complexExterior_add_I_smul_commutator (SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) α)
    | succ l =>
      have hdα : k + 1 + 1 + l = m := by omega
      have hAnti : Aℂ k (SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) α) +
          SmoothForm.complexifyₗ (SmoothForm.codifferential o hdα) (Aℂ (k + 1) α) = 0 := by
        simpa only [Aℂ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun
            (complexifiedRealCommutator_codifferential_anticommute o hJ hσ hg hα hdα) α
      rw [complexCommutator_apply_of_delBar_eq_zero α hClosed, map_smul] at hAnti
      have hI := congrArg (fun u : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) => Complex.I • u) hAnti
      simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at hI
      have hδd : SmoothForm.complexifyₗ (SmoothForm.codifferential o hdα) (dℂ (k + 1) α) =
          Complex.I • Aℂ k (SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) α) :=
        (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hI)).symm
      simp only [SmoothForm.complexHodgeLaplacian_def,
        SmoothForm.hodgeLaplacian_add_one_add_one_eq_comp_add_comp o hα hdα,
        complexifyFormMap_add, SmoothForm.complexifyₗ_comp, complexifyExteriorDerivative,
        LinearMap.add_apply, LinearMap.comp_apply, hδd]
      exact (add_comm _ _).trans
        (complexExterior_add_I_smul_commutator (SmoothForm.complexifyₗ (SmoothForm.codifferential o hα) α))
  have complexHodgeLaplacian_delBar_closed_functions {m l : ℕ}
      (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (hσ : σ.IsClosed)
      (hg : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
      (h : 0 + l = m) (α : SmoothForm 𝓘(ℝ, E) M ℂ 0) (hClosed : J.delBar α = 0) :
      SmoothForm.complexHodgeLaplacian o h α = 0 := by
    cases l with
    | zero =>
      simp [SmoothForm.complexHodgeLaplacian_def, SmoothForm.complexifyₗ_apply]
    | succ l =>
      have hJ := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold (E := E) (M := M)
      have hdα : 0 + 1 + l = m := by omega
      have hZero : (SmoothForm.complexifyₗ (SmoothForm.codifferential o hdα)) (Aℂ 0 α) = 0 := by
        simpa only [Aℂ, LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun
            (codifferential_complexifiedRealCommutator_functions_eq_zero o hJ hσ hg hdα) α
      rw [complexCommutator_apply_of_delBar_eq_zero α hClosed, map_smul] at hZero
      rw [SmoothForm.complexHodgeLaplacian_def,
        SmoothForm.hodgeLaplacian_zero_add_one_eq_comp o h hdα,
        SmoothForm.complexifyₗ_comp, complexifyExteriorDerivative, LinearMap.comp_apply]
      exact (smul_eq_zero.mp hZero).resolve_left Complex.I_ne_zero

  let o := complexManifoldOrientation E M
  have hJ := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold (E := E) (M := M)
  have hg := hσ.compatible.inner_eq_eval₂
  have hClosed := (Dolbeault.mem_closedForms p 0 α.val).mp α.property
  cases p with
  | zero =>
    exact complexHodgeLaplacian_delBar_closed_functions o hσ.isClosed hg hkl α.val.val hClosed
  | succ p =>
    have hType := (J.mem_typeForms (p + 1) 0 α.val.val).mp α.val.property
    have hImageType := hType.complexHodgeLaplacian o hJ hσ.isClosed hg hkl
    have hFormula := complexHodgeLaplacian_delBar_closed_positive (k := p)
      o hσ.isClosed hg hkl α.val.val hClosed
    calc
      _ = J.typeProjection (p + 1) 0 (SmoothForm.complexHodgeLaplacian o hkl α.val.val) :=
        hImageType.typeProjection_self.symm
      _ = _ := by rw [hFormula, map_smul, J.typeProjection_zero_right_delBar_eq_zero, smul_zero]

end HodgeAtoms

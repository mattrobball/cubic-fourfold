module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_harmonic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric

import SymplecticGeometry.Geometry.Manifold.DeRham.Integration.Bijective
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_harmonic.native_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData.api

public section

open Bundle
open scoped RealInnerProductSpace TauCeti.ComplexManifold

open CategoryTheory TauCeti ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms

universe u

/-- A harmonic closed `(1,1)` form, real-valued at every point, whose wedge with
`σ^(n-1)` has integral zero is pointwise primitive for `σ`: the wedge is a harmonic
top form, hence a constant multiple of the volume form, and the integral condition
forces the constant to vanish. In Lean the wedge is written with the real part of
`α`, which equals `α` itself since `α` is real-valued. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_harmonic_pointwise_primitive"]
theorem hodgeRiemannPrimitive11_harmonic_pointwise_primitive
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M]
    (n : ℕ) (hn : Module.finrank ℂ E = n)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (α : (HodgeAtoms.closedForms E M).1 (1 + 1))
    (hα : α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
      (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
            (E := E) x _).symm)).2.2.1 (1 + 1))
    (hreal : ∀ (y : M) (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, E) y),
      (α.1.1 y u).im = 0)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M
      (Fin (2 * (n - 1) + 2)))
    (hint : TauCeti.integralTopForm o (fun y =>
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ.1 y) (n - 1))
        (Complex.reCLM.compContinuousAlternatingMap
          ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1).1 y))) = 0) :
    ∀ y : M,
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ.1 y) (n - 1))
        (Complex.reCLM.compContinuousAlternatingMap
          ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1).1 y)) = 0 := by
  let I := 𝓘(ℝ, E)
  let a := smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1
  let b := SmoothForm.mapCoeff Complex.reCLM a
  let W (r : ℕ) := SmoothForm.wedge (SmoothForm.wedgePow σ r) b
  have evalW (r : ℕ) (y : M) : (W r).1 y =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ.1 y) r)
        (Complex.reCLM.compContinuousAlternatingMap (a.1 y)) := by
    dsimp only [W, b]
    rw [SmoothForm.wedge_def, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
      SmoothForm.wedgePow_apply, SmoothForm.coe_mapCoeff]
    have hb : RoughForm.mapCoeff Complex.reCLM a.1 y =
        Complex.reCLM.compContinuousAlternatingMap (a.1 y) := by
      apply ContinuousAlternatingMap.ext
      intro v
      exact RoughForm.mapCoeff_apply _ _ _ _
    rw [hb]
  suffices hz : W (n - 1) = 0 by
    intro y
    rw [← evalW, hz]
    rfl
  have hex : W (n - 1) ∈ TauCeti.exactForms I M (2 * (n - 1) + 2) := by
    have hi : integralTopForm o (W (n - 1)).1 = 0 := by
      rw [show (W (n - 1)).1 = _ from funext (evalW (n - 1))]
      exact hint
    simpa using (TauCeti.sub_mem_exactForms_iff_integralTopForm_eq o
      (σ := W (n - 1)) (τ := 0)).mpr (by simpa using hi)
  let m := 2 * Module.finrank ℂ E
  by_cases ht : 2 * (n - 1) + 2 ≤ m
  · let : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x) := inferInstance
    let oc := complexManifoldOrientation E M
    have hW (r : ℕ) (hr : 2 * r + 2 ≤ m) :
        ∃ c : SmoothForm I M ℂ (2 * r + 2),
          c ∈ SymplecticGeometry.complexHarmonicForms oc (Nat.add_sub_of_le hr) ∧
          SmoothForm.mapCoeff Complex.reCLM c = W r := by
      induction r with
      | zero =>
        refine ⟨a, ?_, ?_⟩
        · exact (SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart oc _ _).mpr
            ((mem_harmonicForms_iff_components _ _ hr α.1).mp hα)
        · change b = SmoothForm.wedge (SmoothForm.wedgePow σ 0) b
          rw [SmoothForm.wedgePow_zero_eq σ b, ← SmoothForm.wedgePow_succ b 0,
            SmoothForm.wedgePow_one]
      | succ r ih =>
        obtain ⟨c, hc, he⟩ := ih (by omega)
        let J := SmoothAlmostComplexStructure.ofComplexManifold E M
        have hJ : J.IsIntegrable := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
        have hg (x : M) (v w : TangentSpace I x) : ⟪v, w⟫ = σ.eval₂ x v (J x w) :=
          hσ.compatible.metric_inner x v w
        refine ⟨_, nativeComplexLefschetz_mem_harmonic oc hJ hσ.isClosed hg _
          (Nat.add_sub_of_le hr) c hc, ?_⟩
        have hcoeff : SmoothForm.mapCoeff Complex.reCLM
            (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) c
              (SmoothForm.mapCoeff Complex.ofRealCLM σ)) =
            SmoothForm.wedge (SmoothForm.mapCoeff Complex.reCLM c) σ := by
          rw [SmoothForm.wedgeWith_mapCoeff_right, SmoothForm.wedge_def]
          simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using
            SmoothForm.mapCoeff_wedgeWith
              ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp
                (ContinuousLinearMap.id ℝ ℂ) Complex.ofRealCLM)
              (ContinuousLinearMap.mul ℝ ℝ) Complex.reCLM (ContinuousLinearMap.id ℝ ℝ)
              Complex.reCLM (fun z t => by
                change (z * (t : ℂ)).re = z.re * t
                simp) c σ
        rw [hcoeff, he]
        dsimp only [W]
        rw [SmoothForm.wedgePow_succ]
        apply Subtype.ext
        funext x
        apply ContinuousAlternatingMap.ext
        intro v
        rw [SmoothForm.wedge_assoc_apply, SmoothForm.wedge_assoc_apply,
          SmoothForm.wedge_comm_of_even even_two b σ]
    obtain ⟨c, hc, he⟩ := hW (n - 1) ht
    apply (Submodule.disjoint_def.mp (TauCeti.disjoint_harmonicForms_exactForms oc
      (Nat.add_sub_of_le ht))) _ _ hex
    rw [← he]
    exact ((SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart oc _ c).mp hc).1
  · apply SmoothForm.eq_zero_of_finrank_lt
    rw [finrank_real_of_complex]
    exact lt_of_not_ge ht

end HodgeAtoms

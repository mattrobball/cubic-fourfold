module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.primitive_11_weil_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_properties
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv.api
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

public section

open CategoryTheory TauCeti ContinuousAlternatingMap Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

universe u

/-- Reality makes the real-part projection faithful on this form. Type (1,1) makes its
real part invariant under the simultaneous action of the complex structure. -/
private theorem realPart_nonzero_jInvariant
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (J : SmoothAlmostComplexStructure I M) (φ : SmoothForm I M ℂ (1 + 1))
    (ht : φ ∈ J.typeForms (F := ℂ) 1 1)
    (hr : ∀ x v, (φ.val x v).im = 0) (hne : φ ≠ 0) :
    let a := SmoothForm.mapCoeff Complex.reCLM φ
    a ≠ 0 ∧ ∀ x (u v : TangentSpace I x), a.val x ![J x u, J x v] = a.val x ![u, v] := by
  intro a
  have ha (x : M) (v : Fin 2 → TangentSpace I x) : a.val x v = (φ.val x v).re := by
    dsimp only [a]
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact Complex.reCLM_apply _
  constructor
  · intro hz
    apply hne
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    apply Complex.ext
    · rw [← ha, hz]
      exact Eq.refl _
    · exact hr x v
  · intro x u v
    have h := ((J.mem_typeForms 1 1 φ).mp ht).apply x
    have hd : (J.toEndomorphism x).alternatingDerivation (φ.val x) = 0 := by
      rw [h.alternatingDerivation_eq, sub_self, zero_mul, zero_smul]
    have hv := ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two
      (J.toEndomorphism x) (φ.val x) u (J x v)
    rw [hd] at hv
    change 0 = φ.val x ![J x u, J x v] + φ.val x ![u, J x (J x v)] at hv
    rw [J.apply_apply, ContinuousAlternatingMap.apply_vecCons_neg_right, ← sub_eq_add_neg] at hv
    rw [ha, ha, sub_eq_zero.mp hv.symm]

open scoped TauCeti.ComplexManifold in
/-- A nonzero smooth real form has strictly positive integrated squared norm in the
metric and volume determined by a Kähler form. -/
theorem tamingIntegral_normSq_pos
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NeZero (Module.finrank ℂ E)] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {k : ℕ} (a : SmoothForm 𝓘(ℝ, E) M ℝ k) (hne : a ≠ 0) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      hσ.compatible.riemannianBundle
    0 < formPowIntegral σ (fun x =>
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k (a.val x) (a.val x)) := by
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    hσ.compatible.riemannianBundle
  obtain ⟨x, hx⟩ : ∃ x, a.val x ≠ 0 := by
    by_contra! hz
    exact hne (Subtype.ext (funext hz))
  exact hσ.compatible.tames.formPowIntegral_pos
    (a.isSmoothForm.contMDiff_alternatingFormInner a.isSmoothForm).continuous
    (fun y => alternatingFormInner_self_nonneg (a.val y)) (x₀ := x)
    (lt_of_le_of_ne (alternatingFormInner_self_nonneg (a.val x))
      (fun h => hx (alternatingFormInner_self_eq_zero.mp h.symm)))


/-- A nonzero real closed `(1,1)` form that is pointwise primitive for a Kähler form `σ`
has strictly negative integral of `σ^(n-2) ∧ α ∧ α`, by the pointwise Weil identity
integrated against the volume form. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_primitive_integral_negative"]
theorem hodgeRiemannPrimitive11_primitive_integral_negative
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (n : ℕ) (hn : Module.finrank ℂ E = n) (hn2 : 2 ≤ n)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M))
    (α : (HodgeAtoms.closedForms E M).1 (1 + 1))
    (hαtype : HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 1 1)
    (hreal : ∀ (y : M) (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, E) y),
      (α.1.1 y u).im = 0)
    (hprim : ∀ y : M,
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ.1 y) (n - 1))
        (Complex.reCLM.compContinuousAlternatingMap
          ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1).1 y)) = 0)
    (hne : α ≠ 0) :
    let o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * (n - 2) + (2 + 2))) :=
      (TauCeti.complexManifoldOrientation E M).reindex (finCongr (by omega))
    TauCeti.integralTopForm o (fun y =>
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ.1 y) (n - 2))
        (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (Complex.reCLM.compContinuousAlternatingMap
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1).1 y))
          (Complex.reCLM.compContinuousAlternatingMap
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1) α.1).1 y)))) < 0 := by
  subst n
  intro o
  let n := Module.finrank ℂ E
  let : NeZero (Module.finrank ℂ E) := ⟨by omega⟩
  let I := 𝓘(ℝ, E)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let e := smoothKFormsToSmoothFormEquiv (E := E) M (1 + 1)
  let φ := e α.val
  let a := SmoothForm.mapCoeff Complex.reCLM φ
  have hr (x : M) (v : Fin (1 + 1) → TangentSpace I x) : (φ.val x v).im = 0 := by
    have hv : φ.val = α.val.val :=
      smoothKFormsToSmoothFormEquiv_val (E := E) M (1 + 1) α.val
    rw [hv]
    exact hreal x v
  have hφ : φ ≠ 0 := by
    intro hz
    apply hne
    apply Subtype.ext
    exact e.injective (hz.trans e.toLinearMap.map_zero.symm)
  obtain ⟨ha, haJ⟩ := realPart_nonzero_jInvariant J φ hαtype hr hφ
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) :=
    hσ.compatible.riemannianBundle
  let g : M → ℝ := fun x => alternatingFormInner (TangentSpace I x) 2 (a.val x) (a.val x)
  let c : ℝ := ((n - 2).factorial : ℝ) / n.factorial
  have hp : formPowIntegral σ (fun x => -c * g x) < 0 := by
    rw [formPowIntegral_const_mul]
    have hc : 0 < c := div_pos (by exact_mod_cast Nat.factorial_pos (n - 2))
      (by exact_mod_cast Nat.factorial_pos n)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (tamingIntegral_normSq_pos σ hσ a ha)
  refine lt_of_eq_of_lt ?_ hp
  dsimp only [o]
  rw [integralTopForm_reindex_finCongr, formPowIntegral_def]
  apply congrArg (integralTopForm (complexManifoldOrientation E M))
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [RoughForm.cast_apply, SmoothForm.wedgePow_apply, _root_.smul_apply, smul_eq_mul, neg_mul]
  have hinner (y : M) (u w : TangentSpace I y) :
      inner ℝ u w = σ.eval₂ y u (J y w) := hσ.compatible.metric_inner y u w
  have hω := SmoothTwoForm.val_eq_alternatingFormEquiv_kahlerForm (J := J) (σ := σ) hinner x
  have hJ := SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq
    (J := J) (σ := σ) hinner x
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * n :=
    ((complexManifoldOrientation E M).finrank_tangentSpace_eq x).trans (Fintype.card_fin _)
  have hax : a.val x = Complex.reCLM.compContinuousAlternatingMap (φ.val x) := by
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only [a]
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact Eq.refl _
  dsimp only [φ, e] at hax
  have hpx := hprim x
  rw [hω, ← hax] at hpx
  have hw := primitive11_weilIdentity (J.almostComplexStructureAt x)
    (by
      intro u w
      rw [J.almostComplexStructureAt_apply, J.almostComplexStructureAt_apply]
      exact hJ u w) hdim hn2 (a.val x)
    (by
      intro u w
      rw [J.almostComplexStructureAt_apply, J.almostComplexStructureAt_apply]
      exact haJ x u w) hpx (v ∘ Fin.cast (by dsimp only [n]; omega))
  dsimp only at hw
  rw [← hω] at hw
  rw [← hax]
  exact hw

end HodgeAtoms

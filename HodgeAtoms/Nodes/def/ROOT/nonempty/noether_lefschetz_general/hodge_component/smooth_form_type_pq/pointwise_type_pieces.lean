module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace.api

@[expose] public section

open scoped BigOperators

universe u

set_option quotPrecheck false in
/-- Transport the TauCeti derivation's eigenspace to algebraic alternating maps.
The source carries the real module topology, which in finite dimension agrees with any
Hausdorff real vector-space topology. -/
local notation "alternatingEigenspace(" V ", " J ", " k ", " c ")" =>
  (letI : TopologicalSpace V := moduleTopology ℝ V
   letI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
   let Jc : V →L[ℝ] V := ⟨J, IsModuleTopology.continuous_of_linearMap J⟩
   (Module.End.eigenspace (Jc.alternatingDerivation (ι := Fin k) (F := ℂ)) c).map
     ContinuousAlternatingMap.toAlternatingMapLinear)

set_option quotPrecheck false in
/-- The degree-`p + q` eigenspace of the complex structure in algebraic alternating maps. -/
local notation "complexTypeEigenspace(" V ", " p ", " q ")" =>
  HodgeAtoms.complexTypeEigenspace V p q

private theorem alternatingDerivation_eq_smul_iff
    {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {k : ℕ} (J : V →L[ℝ] V) (ξ : V [⋀^Fin k]→L[ℝ] ℂ) (c : ℂ) :
    J.alternatingDerivation ξ = c • ξ ↔
      (J : V →ₗ[ℝ] V).alternatingDerivation ξ.toAlternatingMap = c • ξ.toAlternatingMap := by
  rw [← ContinuousAlternatingMap.toAlternatingMap_injective.eq_iff,
    ContinuousLinearMap.toAlternatingMap_alternatingDerivation]
  rfl

/-- In algebraic alternating forms, the transported eigenspace has the same eigenvalue equation. -/
theorem HodgeAtoms.mem_alternatingEigenspace_iff
    (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] V) (k : ℕ) (c : ℂ) (ξ : V [⋀^Fin k]→ₗ[ℝ] ℂ) :
    ξ ∈ alternatingEigenspace(V, J, k, c) ↔ J.alternatingDerivation ξ = c • ξ := by
  letI : TopologicalSpace V := moduleTopology ℝ V
  letI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  letI : IsTopologicalAddGroup V := { continuous_neg := IsModuleTopology.continuous_neg ℝ V }
  letI : T2Space V := by
    let b := Module.finBasis ℝ V
    exact T2Space.of_injective_continuous b.equivFun.injective
      (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  let Jc : V →L[ℝ] V := ⟨J, IsModuleTopology.continuous_of_linearMap J⟩
  show ξ ∈ (Module.End.eigenspace (Jc.alternatingDerivation (ι := Fin k) (F := ℂ)) c).map
    ContinuousAlternatingMap.toAlternatingMapLinear ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact (alternatingDerivation_eq_smul_iff Jc η _).mp (Module.End.mem_eigenspace_iff.mp hη)
  · intro h
    let η := AlternatingMap.toContinuousAlternatingMap ξ
    have hη : η.toAlternatingMap = ξ := by
      rw [← AlternatingMap.toContinuousAlternatingMap_symm_apply]
      exact LinearEquiv.symm_apply_apply _ _
    refine ⟨η, Module.End.mem_eigenspace_iff.mpr
      ((alternatingDerivation_eq_smul_iff Jc η _).mpr ?_), hη⟩
    rw [hη]
    exact h

/-- The eigenvalue equation for bidegree `(p,q)` in the algebraic ambient space. -/
theorem HodgeAtoms.mem_complexTypeEigenspace_iff
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p q : ℕ) (ξ : V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) :
    ξ ∈ complexTypeEigenspace(V, p, q) ↔
      ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ).alternatingDerivation ξ =
        (((p : ℂ) - q) * Complex.I) • ξ :=
  HodgeAtoms.complexTypeEigenspace_mem_iff V p q ξ

/-- The forgetful map identifies TauCeti's pointwise type predicate with membership in the
transported eigenspace. -/
theorem HodgeAtoms.isOfType_iff_mem_complexTypeEigenspace
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (p q : ℕ) (ξ : V [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    ξ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p q ↔
      ξ.toAlternatingMap ∈ complexTypeEigenspace(V, p, q) := by
  rw [ContinuousAlternatingMap.isOfType_iff, HodgeAtoms.mem_complexTypeEigenspace_iff]
  exact and_iff_right rfl |>.trans
    (alternatingDerivation_eq_smul_iff (Complex.I • ContinuousLinearMap.id ℝ V) ξ _)

/-- Every real-linear complex-valued covector on a complex vector space has its unique sum of
complex-linear and complex-antilinear parts, with the usual projection formulas. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces.covector_type_decomposition"]
theorem HodgeAtoms.pointwiseCovectorTypeDecomposition
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℝ] ℂ) :
    (∃! pair : (V →ₗ[ℝ] ℂ) × (V →ₗ[ℝ] ℂ),
      (∀ v, pair.1 (Complex.I • v) = Complex.I * pair.1 v) ∧
      (∀ v, pair.2 (Complex.I • v) = -Complex.I * pair.2 v) ∧
      pair.1 + pair.2 = f) ∧
    (∀ pair : (V →ₗ[ℝ] ℂ) × (V →ₗ[ℝ] ℂ),
      (∀ v, pair.1 (Complex.I • v) = Complex.I * pair.1 v) ∧
      (∀ v, pair.2 (Complex.I • v) = -Complex.I * pair.2 v) ∧
      pair.1 + pair.2 = f →
      (∀ v, pair.1 v = (f v - Complex.I * f (Complex.I • v)) / 2) ∧
      (∀ v, pair.2 v = (f v + Complex.I * f (Complex.I • v)) / 2)) := by
  classical
  letI : TopologicalSpace V := moduleTopology ℝ V
  letI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  let J₀ := (LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ
  let J : V →L[ℝ] V := ⟨J₀, IsModuleTopology.continuous_of_linearMap J₀⟩
  let fc : V →L[ℝ] ℂ := ⟨f, IsModuleTopology.continuous_of_linearMap f⟩
  let e := ContinuousAlternatingMap.ofSubsingleton ℝ V ℂ (0 : Fin 1)
  let ω := e fc
  let alpha : V →ₗ[ℝ] ℂ := (e.symm (J.typeProjection 1 0 ω)).toLinearMap
  let beta : V →ₗ[ℝ] ℂ := (e.symm (J.typeProjection 0 1 ω)).toLinearMap
  have hJ2 (v : V) : J (J v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    simp [smul_smul, Complex.I_mul_I]
  have hAlphaFormula (v : V) : alpha v = (f v - Complex.I * f (J v)) / 2 := by
    change (e.symm (J.typeProjection 1 0 ω)) v = _
    simp only [e, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
      ContinuousLinearMap.typeProjection_one_zero, LinearMap.smul_apply, LinearMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      one_apply_eq_self, smul_eq_mul, ← Matrix.vec_single_eq_const v,
      ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one]
    change (2 : ℂ)⁻¹ * (f v - Complex.I * f (J v)) = _
    ring
  have hBetaFormula (v : V) : beta v = (f v + Complex.I * f (J v)) / 2 := by
    change (e.symm (J.typeProjection 0 1 ω)) v = _
    simp only [e, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
      ContinuousLinearMap.typeProjection_zero_one, LinearMap.smul_apply, LinearMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      one_apply_eq_self, smul_eq_mul, ← Matrix.vec_single_eq_const v,
      ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one]
    change (2 : ℂ)⁻¹ * (f v + Complex.I * f (J v)) = _
    ring
  have hAlpha : ∀ v, alpha (J v) = Complex.I * alpha v := by
    intro v
    rw [hAlphaFormula (J v), hAlphaFormula v, hJ2 v]
    simp only [map_neg]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hBeta : ∀ v, beta (J v) = -Complex.I * beta v := by
    intro v
    rw [hBetaFormula (J v), hBetaFormula v, hJ2 v]
    simp only [map_neg]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hSum : alpha + beta = f := by
    ext v
    change alpha v + beta v = f v
    rw [hAlphaFormula, hBetaFormula]
    ring
  have hFormulas : ∀ pair : (V →ₗ[ℝ] ℂ) × (V →ₗ[ℝ] ℂ),
      (∀ v, pair.1 (Complex.I • v) = Complex.I * pair.1 v) ∧
      (∀ v, pair.2 (Complex.I • v) = -Complex.I * pair.2 v) ∧
      pair.1 + pair.2 = f →
      (∀ v, pair.1 v = (f v - Complex.I * f (Complex.I • v)) / 2) ∧
      (∀ v, pair.2 v = (f v + Complex.I * f (Complex.I • v)) / 2) := by
    intro pair hp
    constructor
    · intro v
      rw [← hp.2.2]
      simp only [LinearMap.add_apply, hp.1 v, hp.2.1 v]
      ring_nf
      rw [Complex.I_sq]
      ring
    · intro v
      rw [← hp.2.2]
      simp only [LinearMap.add_apply, hp.1 v, hp.2.1 v]
      ring_nf
      rw [Complex.I_sq]
      ring
  refine ⟨⟨(alpha, beta), ⟨?_, ?_, hSum⟩, ?_⟩, hFormulas⟩
  · exact hAlpha
  · exact hBeta
  · intro pair hp
    have hPairFormulas := hFormulas pair hp
    apply Prod.ext
    · ext v
      exact (hPairFormulas.1 v).trans (hAlphaFormula v).symm
    · ext v
      exact (hPairFormulas.2 v).trans (hBetaFormula v).symm

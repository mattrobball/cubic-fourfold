module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Topology.Algebra.Module.FiniteDimension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace.api

set_option quotPrecheck false in
/-- The degree-`p + q` eigenspace of the complex structure in algebraic alternating maps. -/
local notation "complexTypeEigenspace(" V ", " p ", " q ")" =>
  HodgeAtoms.complexTypeEigenspace V p q

public section

open scoped BigOperators

universe u

/-- The native type projections decompose algebraic covectors into the transported type pieces. -/
@[blueprint "pointwise_direct_sum_native_projections"]
theorem HodgeAtoms.pointwiseDirectSum_native_projections
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (k : ℕ)
    (ω : V [⋀^Fin k]→ₗ[ℝ] ℂ) :
    letI : TopologicalSpace V := moduleTopology ℝ V
    letI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
    let J : V →L[ℝ] V :=
      ⟨(LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ,
        IsModuleTopology.continuous_of_linearMap _⟩
    ∃ ξ : V [⋀^Fin k]→L[ℝ] ℂ, ξ.toAlternatingMap = ω ∧
      (∑ pq : Finset.antidiagonal k, (J.typeProjection pq.1.1 pq.1.2 ξ).toAlternatingMap) = ω ∧
      ∀ pq : Finset.antidiagonal k,
        (J.typeProjection pq.1.1 pq.1.2 ξ).toAlternatingMap ∈
          (complexTypeEigenspace(V, pq.1.1, pq.1.2)).map
            (AlternatingMap.domDomCongrₗ ℂ
              (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap := by
  classical
  let : TopologicalSpace V := moduleTopology ℝ V
  let : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  intro J
  let : IsTopologicalAddGroup V := { continuous_neg := IsModuleTopology.continuous_neg ℝ V }
  let : T2Space V := by
    let b := Module.finBasis ℝ V
    exact T2Space.of_injective_continuous b.equivFun.injective
      (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  let ξ := AlternatingMap.toContinuousAlternatingMap ω
  have hξ : ξ.toAlternatingMap = ω := by
    rw [← AlternatingMap.toContinuousAlternatingMap_symm_apply]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨ξ, hξ, ?_, ?_⟩
  · change (∑ pq : Finset.antidiagonal k,
      (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℂ))
        (J.typeProjection pq.1.1 pq.1.2 ξ)) = ω
    rw [← map_sum, Finset.sum_coe_sort
      (Finset.antidiagonal k) (fun pq : ℕ × ℕ => J.typeProjection pq.1 pq.2 ξ),
      J.sum_typeProjection]
    exact hξ
  · rintro ⟨⟨p, q⟩, hpq⟩
    have h : p + q = k := Finset.mem_antidiagonal.mp hpq
    subst k
    have hJ (x : V) : J (J x) = -x := by
      change Complex.I • (Complex.I • x) = -x
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have ht := ContinuousLinearMap.isOfType_typeProjection hJ (p := p) (q := q) rfl ξ
    refine ⟨_, ?_, by ext v; rfl⟩
    refine (HodgeAtoms.complexTypeEigenspace_mem_iff V p q _).mpr ?_
    have hderiv := congrArg ContinuousAlternatingMap.toAlternatingMap ht.alternatingDerivation_eq
    simpa [ContinuousLinearMap.toAlternatingMap_alternatingDerivation, J] using hderiv

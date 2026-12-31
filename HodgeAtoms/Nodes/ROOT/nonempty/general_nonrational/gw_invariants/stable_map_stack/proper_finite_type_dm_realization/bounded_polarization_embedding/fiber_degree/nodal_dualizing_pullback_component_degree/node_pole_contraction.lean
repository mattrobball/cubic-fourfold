module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_determinant_contraction

public section

open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- A quasi-isomorphism from a two-term complex to a module in degree zero, surjective in each
degree, makes the two-term complex a resolution of that module. -/
theorem injective_exact_of_quasiIso_zero_target {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f] (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom) [Subsingleton (L.X (-1))] :
    Function.Injective (K.d (-1) 0).hom ∧
      Function.Exact (K.d (-1) 0).hom (f.f 0).hom := by
  have h := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
  have hinj := h.2.2.1
  have hex := h.2.2.2.1
  have hmem : ∀ x : K.X (-1), x ∈ LinearMap.ker (f.f (-1)).hom := fun x =>
    LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  refine ⟨fun x y hxy => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact congrArg Subtype.val (hinj (a₁ := ⟨x, hmem x⟩) (a₂ := ⟨y, hmem y⟩) hxy)
  · obtain ⟨w, hw⟩ := (hex z).mp hz
    exact ⟨w.1, hw⟩
  · rintro ⟨x, hx⟩
    exact (hex z).mpr ⟨⟨x, hmem x⟩, hx⟩

/-- The determinant comparison of the cotangent complex of a node `x₀ x₁ = 0`, evaluated where a
coordinate `x_j` is invertible on `dx₁ ∧ dx₀` contracted against the class `t` of the equation,
whose differential is `x₀ dx₁ + x₁ dx₀`: the result is `(-1)^j dx_j / x_j`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_pole_contraction"]
theorem node_pole_contraction {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    (hK : HasTwoTermProjectiveRanks K 2 1) (hL : HasTwoTermProjectiveRanks L 1 0)
    (f : K ⟶ L) [QuasiIso f] (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom) [Subsingleton (L.X (-1))]
    (t : K.X (-1)) (e : Fin 2 → K.X 0) (x : Fin 2 → A) (hx : x 0 * x 1 = 0)
    (ht : (K.d (-1) 0).hom t = x 0 • e 1 + x 1 • e 0)
    (ψ : Module.Dual A (⋀[A]^1 (K.X (-1)))) (hψ : ψ (ιMulti A 1 ![t]) = 1)
    (j : Fin 2) (hj : IsUnit (x j)) :
    x j • affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁ (ιMulti A 2 ![e 1, e 0] ⊗ₜ[A] ψ) =
      (-1 : A) ^ (j : ℕ) • (ιMulti A 1 ![(f.f 0).hom (e j)] ⊗ₜ[A]
        (exteriorPower.zeroEquiv A (L.X (-1))).toLinearMap) := by
  obtain ⟨hd, hex⟩ := injective_exact_of_quasiIso_zero_target hK hL f hs₀ hs₁
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · have h1 : x 1 = 0 := hj.mul_right_eq_zero.mp hx
    have h := affineSurjectiveTwoTermDetIso_smul_wedge hK hL f hs₀ hs₁ hd hex t (e 1) (e 0)
      (x 0) (by rw [ht, h1, zero_smul, add_zero]) ψ
    rw [hψ, one_smul] at h
    change _ = (-1 : A) ^ 0 • _
    rw [pow_zero, one_smul, ← map_smul, TensorProduct.smul_tmul']
    exact h
  · have h0 : x 0 = 0 := hj.mul_left_eq_zero.mp hx
    have h := affineSurjectiveTwoTermDetIso_smul_wedge hK hL f hs₀ hs₁ hd hex t (e 0) (e 1)
      (x 1) (by rw [ht, h0, zero_smul, zero_add]) ψ
    rw [hψ, one_smul] at h
    have hv : ![e 1, e 0] = ![e 0, e 1] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext k
      fin_cases k <;> simp
    have hw : (ιMulti A 2 ![e 1, e 0] : ⋀[A]^2 (K.X 0)) = -ιMulti A 2 ![e 0, e 1] := by
      rw [hv]
      exact (ιMulti A 2 (M := K.X 0)).map_swap ![e 0, e 1] (by decide)
    have hw' : (ιMulti A 2 ![e 1, e 0] : ⋀[A]^2 (K.X 0)) =
        (-1 : A) • ιMulti A 2 ![e 0, e 1] := by
      rw [hw]
      first
      | exact (neg_one_smul A (ιMulti A 2 ![e 0, e 1])).symm
      | exact (neg_one_smul A (ιMulti A 2 ![e 0, e 1] : ⋀[A]^2 (K.X 0))).symm
      | module
    change _ = (-1 : A) ^ 1 • _
    rw [pow_one, hw', ← TensorProduct.smul_tmul', map_smul, smul_comm]
    refine congrArg (fun t => (-1 : A) • t) ?_
    rw [← map_smul, TensorProduct.smul_tmul']
    exact h

end HodgeAtoms

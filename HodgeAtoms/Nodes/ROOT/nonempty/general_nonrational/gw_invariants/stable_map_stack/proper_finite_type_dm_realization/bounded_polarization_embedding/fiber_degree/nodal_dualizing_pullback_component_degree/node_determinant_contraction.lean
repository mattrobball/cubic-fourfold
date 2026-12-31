module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_surj_det_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula

public section

open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The determinant comparison of a two-term complex of ranks `(2, 1)` with a line in degree
zero, evaluated on a wedge `e₁ ∧ e₀` when the differential of `t` is `c e₁`: multiplied by `c`
it becomes the contraction against `t` times the image of `e₀`. For the node `u v = 0` this is
where the simple pole comes from, with `t = u v`, `c = u`, `e₁ = dv` and `e₀ = du`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_determinant_contraction"]
theorem affineSurjectiveTwoTermDetIso_smul_wedge {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    (hK : HasTwoTermProjectiveRanks K 2 1) (hL : HasTwoTermProjectiveRanks L 1 0)
    (f : K ⟶ L) [QuasiIso f] (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom) [Subsingleton (L.X (-1))]
    (hd : Function.Injective (K.d (-1) 0).hom)
    (hex : Function.Exact (K.d (-1) 0).hom (f.f 0).hom)
    (t : K.X (-1)) (e₁ e₀ : K.X 0) (c : A) (ht : (K.d (-1) 0).hom t = c • e₁)
    (ψ : Module.Dual A (⋀[A]^1 (K.X (-1)))) :
    affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
        ((c • ιMulti A 2 ![e₁, e₀]) ⊗ₜ[A] ψ) =
      ψ (ιMulti A 1 ![t]) •
        (ιMulti A 1 ![(f.f 0).hom e₀] ⊗ₜ[A]
          (exteriorPower.zeroEquiv A (L.X (-1))).toLinearMap) := by
  have := hK.finite₁
  have := hK.projective₁
  have := hL.finite₀
  have := hL.projective₀
  have h := surjDet_zeroTarget_standard hK hL f hs₀ hs₁ hd hex rfl ![t]
    (ιMulti A 1 ![(f.f 0).hom e₀]) ψ
  have hw := sesDetIso_lift_formula hK.rank₁ hL.rank₀ (K.d (-1) 0).hom (f.f 0).hom hd hex hs₀
    ![t] ![(f.f 0).hom e₀] ![e₀] (fun j => by fin_cases j; rfl)
  have hv : (Fin.append ((K.d (-1) 0).hom ∘ ![t]) ![e₀] : Fin (1 + 1) → K.X 0) =
      ![c • e₁, e₀] := by
    funext j
    fin_cases j
    · exact ht
    · rfl
  have hsm : (ιMulti A 2 ![c • e₁, e₀] : ⋀[A]^2 (K.X 0)) = c • ιMulti A 2 ![e₁, e₀] := by
    have h := (ιMulti A 2 (M := K.X 0)).map_update_smul ![e₁, e₀] 0 c e₁
    have h₁ : Function.update ![e₁, e₀] 0 (c • e₁) = ![c • e₁, e₀] := by
      funext j
      fin_cases j <;> simp
    have h₂ : Function.update ![e₁, e₀] 0 e₁ = ![e₁, e₀] :=
      Function.update_eq_self (0 : Fin 2) ![e₁, e₀]
    rw [h₁, h₂] at h
    exact h
  exact (congrArg (fun x : ⋀[A]^2 (K.X 0) =>
    affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁ (x ⊗ₜ[A] ψ))
      (hw.trans ((congrArg (ιMulti A 2) hv).trans hsm)).symm).trans h

end HodgeAtoms

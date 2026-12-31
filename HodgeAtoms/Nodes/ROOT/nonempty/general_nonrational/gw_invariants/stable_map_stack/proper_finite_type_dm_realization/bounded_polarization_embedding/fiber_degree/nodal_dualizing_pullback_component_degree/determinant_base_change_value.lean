module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The base change of a determinant line `Λ^d M₀ ⊗ (Λ^k M₁)^∨` along `A → B`, followed by
isomorphisms `B ⊗ M₀ ≅ N₀` and `B ⊗ M₁ ≅ N₁`, sends a wedge of vectors of `M₀` tensored with a
functional `φ` to the wedge of their images tensored with a functional whose value on the image
of a wedge of vectors of `M₁` is the image of the value of `φ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.determinant_base_change_value"]
theorem determinant_base_change_value {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (d k : ℕ) (M₀ M₁ : ModuleCat.{u} A) (N₀ N₁ : ModuleCat.{u} B)
    [Module.Finite A (⋀[A]^k M₁)] [Module.Projective A (⋀[A]^k M₁)]
    (w₀ : ModuleCat.of B (B ⊗[A] M₀) ≅ N₀) (w₁ : ModuleCat.of B (B ⊗[A] M₁) ≅ N₁)
    (x : Fin d → M₀) (t : Fin k → M₁) (φ : Module.Dual A (⋀[A]^k M₁)) :
    ∃ φ' : Module.Dual B (⋀[B]^k N₁),
      φ' (exteriorPower.ιMulti B k fun j => w₁.hom ((1 : B) ⊗ₜ[A] t j)) =
        algebraMap A B (φ (exteriorPower.ιMulti A k t)) ∧
      (TensorProduct.congr (w₀.toLinearEquiv.exteriorPower d)
          ((w₁.toLinearEquiv.exteriorPower k).symm.dualMap))
        ((TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^d M₀)
            (Module.Dual A (⋀[A]^k M₁)) ≪≫ₗ
          TensorProduct.congr (exteriorPower.baseChangeEquiv A M₀ B d)
            (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[A]^k M₁) A ≪≫ₗ
              LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] (⋀[A]^k M₁)))
                ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
              LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A M₁ B k)
                (LinearEquiv.refl B B)))
          ((1 : B) ⊗ₜ[A] (exteriorPower.ιMulti A d x ⊗ₜ[A] φ))) =
        (exteriorPower.ιMulti B d fun j => w₀.hom ((1 : B) ⊗ₜ[A] x j)) ⊗ₜ[B] φ' := by
  let H := Stacks.TwoTermComplex.homBaseChangeEquiv (R := A) B (⋀[A]^k M₁) A
  let e := exteriorPower.baseChangeEquiv A M₁ B k
  let l := (lidEquivBC (A := A) (B := B)).toLinearEquiv
  let ψ : Module.Dual B (⋀[B]^k (B ⊗[A] M₁)) :=
    LinearEquiv.arrowCongr e (LinearEquiv.refl B B)
      (LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] (⋀[A]^k M₁))) l (H ((1 : B) ⊗ₜ[A] φ)))
  have hψ : ψ (exteriorPower.ιMulti B k fun j => (1 : B) ⊗ₜ[A] t j) =
      algebraMap A B (φ (exteriorPower.ιMulti A k t)) := by
    have he : e.symm (exteriorPower.ιMulti B k fun j => (1 : B) ⊗ₜ[A] t j) =
        (1 : B) ⊗ₜ[A] exteriorPower.ιMulti A k t := by
      rw [LinearEquiv.symm_apply_eq, exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul]
    change l (H ((1 : B) ⊗ₜ[A] φ) (e.symm _)) = _
    have hH : H ((1 : B) ⊗ₜ[A] φ) =
        (1 : B) • (LinearMap.baseChange B (φ : (⋀[A]^k M₁) →ₗ[A] A)) :=
      Stacks.TwoTermComplex.homBaseChangeEquiv_tmul (R := A) B (⋀[A]^k M₁) A 1 φ
    rw [he, hH, one_smul, LinearMap.baseChange_tmul]
    refine (lidEquivBC_hom_tmul (1 : B) (φ (exteriorPower.ιMulti A k t))).trans ?_
    rw [one_mul]
  refine ⟨(w₁.toLinearEquiv.exteriorPower k).symm.dualMap ψ, ?_, ?_⟩
  · rw [LinearEquiv.dualMap_apply]
    refine (congrArg ψ ?_).trans hψ
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.exteriorPower_apply_ιMulti]
    rfl
  · have h₀ : exteriorPower.baseChangeEquiv A M₀ B d
        ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A d x) =
          exteriorPower.ιMulti B d fun j => (1 : B) ⊗ₜ[A] x j := by
      rw [exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul]
    have h₁ : TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^d M₀)
        (Module.Dual A (⋀[A]^k M₁)) ((1 : B) ⊗ₜ[A] (exteriorPower.ιMulti A d x ⊗ₜ[A] φ)) =
          ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A d x) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] φ) :=
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul _ _ _ _ _
    rw [LinearEquiv.trans_apply, h₁, TensorProduct.congr_tmul, TensorProduct.congr_tmul, h₀,
      LinearEquiv.exteriorPower_apply_ιMulti]
    rfl

end HodgeAtoms

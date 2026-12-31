module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import Mathlib.LinearAlgebra.Contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula
import Mathlib.LinearAlgebra.ExteriorPower.Basis
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
@[blueprint "HodgeAtoms.sesDetIso_zeroQuotient_wedge"]
theorem sesDetIso_zeroQuotient_wedge {A U V W : Type u} [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [Module.Finite A U] [Module.Projective A U]
    [Module.Finite A W] [Module.Projective A W] {m : ℕ}
    (hU : ∀ p, Module.rankAtStalk (R := A) U p = m)
    (hW : ∀ p, Module.rankAtStalk (R := A) W p = 0)
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (u : Fin m → U) :
    sesDetIso hU hW f g hf hfg hg
      (ιMulti A m u ⊗ₜ[A] ιMulti A 0 (fun _ => (0 : W))) =
      ιMulti A m (f ∘ u) := by
  rw [sesDetIso_lift_formula hU hW f g hf hfg hg u (fun _ => (0 : W))
    (fun _ => (0 : V)) (fun j => Fin.elim0 j)]
  congr 1
  funext j
  exact Fin.append_left (f ∘ u) (fun _ => (0 : V)) j

@[blueprint "HodgeAtoms.sesDetIso_zeroQuotient_dual_wedge_eval"]
theorem sesDetIso_zeroQuotient_dual_wedge_eval {A U V W Z : Type u} [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z]
    [Module.Finite A U] [Module.Projective A U] [Module.Finite A W] [Module.Projective A W]
    {m : ℕ} (hU : ∀ p, Module.rankAtStalk (R := A) U p = m)
    (hW : ∀ p, Module.rankAtStalk (R := A) W p = 0)
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (c : (⋀[A]^m V) ≃ₗ[A] Z) :
    letI := exteriorPower.invertible_of_rankAtStalk_eq hU
    letI := exteriorPower.invertible_of_rankAtStalk_eq hW
    let w := sesDetIso hU hW f g hf hfg hg
    ∀ (α : Module.Dual A (⋀[A]^m U)) (β : Module.Dual A (⋀[A]^0 W)) (u : Fin m → U),
      ((c.dualMap ≪≫ₗ w.dualMap ≪≫ₗ
        (TensorProduct.dualDistribEquiv A (⋀[A]^m U) (⋀[A]^0 W)).symm).symm
          (α ⊗ₜ[A] β)) (c (ιMulti A m (f ∘ u))) =
      β (ιMulti A 0 (fun _ => (0 : W))) * α (ιMulti A m u) := by
  dsimp only
  intro α β u
  rw [← sesDetIso_zeroQuotient_wedge hU hW f g hf hfg hg u]
  simpa only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.dualMap_symm,
    LinearEquiv.dualMap_apply, LinearMap.comp_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_symm] using
    TensorProduct.dualDistribEquiv_tmul_tmul α β (ιMulti A m u) (ιMulti A 0 (fun _ => (0 : W)))
end HodgeAtoms

module
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula

public section
open Module TensorProduct exteriorPower

/-- On pure exterior generators obtained from a short exact sequence, the determinant
isomorphism commutes with scalar extension under the canonical exterior-power base-change
equivalence. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_base_change"]
theorem HodgeAtoms.sesDetIso_baseChange
    {R B U V W : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R W] [Module.Projective R W]
    {a b : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := R) W p = b)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (u : Fin a → U) (w : Fin b → W) (v : Fin b → V)
    (hv : ∀ j, g (v j) = w j) :
    (exteriorPower.baseChangeEquiv R V B (a+b)).symm
      (ιMulti B (a+b)
        (Fin.append ((f.baseChange B) ∘ (fun i => (1 : B) ⊗ₜ[R] u i))
          (fun j => (1 : B) ⊗ₜ[R] v j))) =
      (1 : B) ⊗ₜ[R] HodgeAtoms.sesDetIso ha hb f g hf hfg hg
        (ιMulti R a u ⊗ₜ[R] ιMulti R b w) := by
  have h_lift : HodgeAtoms.sesDetIso ha hb f g hf hfg hg
      (ιMulti R a u ⊗ₜ[R] ιMulti R b w) =
      ιMulti R (a+b) (Fin.append (f ∘ u) v) := by
    exact HodgeAtoms.sesDetIso_lift_formula ha hb f g hf hfg hg u w v hv
  have h_vec :
      Fin.append ((f.baseChange B) ∘ (fun i => (1 : B) ⊗ₜ[R] u i))
          (fun j => (1 : B) ⊗ₜ[R] v j) =
        fun k => (1 : B) ⊗ₜ[R] Fin.append (f ∘ u) v k := by
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [Fin.append]
    · intro j
      simp [Fin.append]
  calc
    _ = (exteriorPower.baseChangeEquiv R V B (a+b)).symm
          (ιMulti B (a+b) (fun k => (1 : B) ⊗ₜ[R] Fin.append (f ∘ u) v k)) := by
      rw [h_vec]
    _ = (1 : B) ⊗ₜ[R] ιMulti R (a+b) (Fin.append (f ∘ u) v) := by
      rw [exteriorPower.baseChangeEquiv_symm_ιMulti_tmul]
      simp
    _ = (1 : B) ⊗ₜ[R] HodgeAtoms.sesDetIso ha hb f g hf hfg hg
          (ιMulti R a u ⊗ₜ[R] ιMulti R b w) := by
      rw [← h_lift]

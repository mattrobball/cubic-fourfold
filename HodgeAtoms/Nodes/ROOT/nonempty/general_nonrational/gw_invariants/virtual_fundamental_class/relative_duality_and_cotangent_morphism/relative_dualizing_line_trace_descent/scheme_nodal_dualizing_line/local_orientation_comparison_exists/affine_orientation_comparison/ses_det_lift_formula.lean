module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_ext_power_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_lift_independent

@[expose] public section
open Module TensorProduct exteriorPower

/-- The determinant isomorphism sends pure exterior products to the exterior product of the
submodule vectors followed by arbitrary lifts of the quotient vectors. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula"]
theorem HodgeAtoms.sesDetIso_lift_formula
    {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R W] [Module.Projective R W]
    {a b : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := R) W p = b)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (u : Fin a → U) (w : Fin b → W) (v : Fin b → V) (hv : ∀ j, g (v j) = w j) :
    HodgeAtoms.sesDetIso ha hb f g hf hfg hg (ιMulti R a u ⊗ₜ[R] ιMulti R b w) =
      ιMulti R (a+b) (Fin.append (f ∘ u) v) := by
  classical
  let s := Classical.choose (g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg))
  have hs : g.comp s = LinearMap.id := Classical.choose_spec
    (g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg))
  have hvanish : ∀ x : Fin (a+1) → U, ιMulti R (a+1) x = 0 :=
    HodgeAtoms.sesDetLiftExtPowerVanish ha
  have hsw (j : Fin b) : g (s (w j)) = w j := by
    have h := congrArg (fun t : W →ₗ[R] W => t (w j)) hs
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have hdiff (j : Fin b) : ∃ x : U, v j - s (w j) = f x := by
    have hker : g (v j - s (w j)) = 0 := by
      rw [map_sub, hv j, hsw j, sub_self]
    have hmem : v j - s (w j) ∈ LinearMap.range f := by
      rw [← LinearMap.exact_iff.mp hfg]
      exact LinearMap.mem_ker.mpr hker
    rcases LinearMap.mem_range.mp hmem with ⟨x, hx⟩
    exact ⟨x, hx.symm⟩
  have h_lift_independent :
      ιMulti R (a+b) (Fin.append (f ∘ u) (s ∘ w)) =
        ιMulti R (a+b) (Fin.append (f ∘ u) v) :=
    (HodgeAtoms.sesDetLiftLiftIndependent hvanish f u v (s ∘ w) hdiff).symm
  change (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s)))
    (ιMulti R a u ⊗ₜ[R] ιMulti R b w) =
      ιMulti R (a+b) (Fin.append (f ∘ u) v)
  simp only [TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.wedge_ιMulti]
  exact h_lift_independent

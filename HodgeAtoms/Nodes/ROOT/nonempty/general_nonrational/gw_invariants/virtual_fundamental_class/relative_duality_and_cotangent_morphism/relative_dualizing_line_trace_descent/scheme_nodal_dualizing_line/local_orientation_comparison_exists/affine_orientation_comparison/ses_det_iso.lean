module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_wedge_bijective

@[expose] public section
open Module TensorProduct exteriorPower

/-- The determinant isomorphism of a short exact sequence of finite projective modules of
constant ranks a and b, defined by wedging the submodule first with a chosen section. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso"]
noncomputable def HodgeAtoms.sesDetIso
    {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R W] [Module.Projective R W]
    {a b : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := R) W p = b)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ⋀[R]^a U ⊗[R] ⋀[R]^b W ≃ₗ[R] ⋀[R]^(a+b) V := by
  let s := Classical.choose (g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg))
  have hs : g.comp s = LinearMap.id := Classical.choose_spec
    (g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg))
  exact LinearEquiv.ofBijective (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s)))
    (private_decl% (HodgeAtoms.sesWedgeBijective ha hb f g s hf hfg hs))

module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula

public section
open Module TensorProduct exteriorPower

/-- The short-exact determinant isomorphism over an R-algebra B, applied to the scalar
extensions of arbitrary exterior powers, is the scalar extension of the determinant
isomorphism over R. -/
@[blueprint "HodgeAtoms.sesDetIso_scalar_extension"]
theorem HodgeAtoms.sesDetIso_scalar_extension
    {R B U V W : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R W] [Module.Projective R W]
    {a b : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := R) W p = b)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Finite B (B ⊗[R] U)] [Module.Projective B (B ⊗[R] U)]
    [Module.Finite B (B ⊗[R] W)] [Module.Projective B (B ⊗[R] W)]
    (haB : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] U) p = a)
    (hbB : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] W) p = b)
    (hfB : Function.Injective (f.baseChange B))
    (hfgB : Function.Exact (f.baseChange B) (g.baseChange B))
    (hgB : Function.Surjective (g.baseChange B))
    (x : ⋀[R]^a U) (y : ⋀[R]^b W) :
    HodgeAtoms.sesDetIso haB hbB (f.baseChange B) (g.baseChange B) hfB hfgB hgB
        ((exteriorPower.baseChangeEquiv R U B a) (1 ⊗ₜ[R] x) ⊗ₜ[B]
          (exteriorPower.baseChangeEquiv R W B b) (1 ⊗ₜ[R] y)) =
      (exteriorPower.baseChangeEquiv R V B (a + b)) (1 ⊗ₜ[R]
        HodgeAtoms.sesDetIso ha hb f g hf hfg hg (x ⊗ₜ[R] y)) := by
  have hpure : ∀ (u : Fin a → U) (w : Fin b → W),
      HodgeAtoms.sesDetIso haB hbB (f.baseChange B) (g.baseChange B) hfB hfgB hgB
          ((exteriorPower.baseChangeEquiv R U B a)
              (1 ⊗ₜ[R] exteriorPower.ιMulti R a u) ⊗ₜ[B]
            (exteriorPower.baseChangeEquiv R W B b)
              (1 ⊗ₜ[R] exteriorPower.ιMulti R b w)) =
        (exteriorPower.baseChangeEquiv R V B (a + b)) (1 ⊗ₜ[R]
          HodgeAtoms.sesDetIso ha hb f g hf hfg hg
            (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R b w)) := by
    intro u w
    choose v hv using fun j => hg (w j)
    have hvB : ∀ j, (g.baseChange B) ((1 : B) ⊗ₜ[R] v j) = (1 : B) ⊗ₜ[R] w j := by
      intro j
      rw [LinearMap.baseChange_tmul, hv j]
    have hB := HodgeAtoms.sesDetIso_lift_formula haB hbB (f.baseChange B) (g.baseChange B)
      hfB hfgB hgB (fun i => (1 : B) ⊗ₜ[R] u i) (fun j => (1 : B) ⊗ₜ[R] w j)
      (fun j => (1 : B) ⊗ₜ[R] v j) hvB
    have hBC := HodgeAtoms.sesDetIso_baseChange (B := B) ha hb f g hf hfg hg u w v hv
    have hEB := congrArg
      (fun z => (exteriorPower.baseChangeEquiv R V B (a + b)) z) hBC
    simp only [LinearEquiv.apply_symm_apply] at hEB
    rw [exteriorPower.baseChangeEquiv_tmul_ιMulti,
      exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, one_smul, hB]
    exact hEB
  have hxmem : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R a)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  have hymem : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R b)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction₂ (p := fun x' y' _ _ =>
    HodgeAtoms.sesDetIso haB hbB (f.baseChange B) (g.baseChange B) hfB hfgB hgB
        ((exteriorPower.baseChangeEquiv R U B a) (1 ⊗ₜ[R] x') ⊗ₜ[B]
          (exteriorPower.baseChangeEquiv R W B b) (1 ⊗ₜ[R] y')) =
      (exteriorPower.baseChangeEquiv R V B (a + b)) (1 ⊗ₜ[R]
        HodgeAtoms.sesDetIso ha hb f g hf hfg hg (x' ⊗ₜ[R] y'))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hxmem hymem
  · intro x' y' hx' hy'
    obtain ⟨u, rfl⟩ := hx'
    obtain ⟨w, rfl⟩ := hy'
    exact hpure u w
  · intro y' _
    simp
  · intro x' _
    simp
  · intro x₁ x₂ z _ _ _ ih₁ ih₂
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
    rw [ih₁, ih₂]
  · intro x' y₁ y₂ _ _ _ ih₁ ih₂
    simp only [TensorProduct.tmul_add, map_add]
    rw [ih₁, ih₂]
  · intro r x' y' _ _ ih
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul' r x' y',
      LinearMapClass.map_smul_of_tower, ← TensorProduct.smul_tmul',
      LinearMapClass.map_smul_of_tower, map_smul, TensorProduct.tmul_smul,
      LinearMapClass.map_smul_of_tower, ih]
  · intro r x' y' _ _ ih
    rw [TensorProduct.tmul_smul r (1 : B) y', TensorProduct.tmul_smul r x' y',
      LinearMapClass.map_smul_of_tower (exteriorPower.baseChangeEquiv R W B b) r
        ((1 : B) ⊗ₜ[R] y'),
      TensorProduct.tmul_smul r
        ((exteriorPower.baseChangeEquiv R U B a) ((1 : B) ⊗ₜ[R] x'))
        ((exteriorPower.baseChangeEquiv R W B b) ((1 : B) ⊗ₜ[R] y')),
      LinearMapClass.map_smul_of_tower
        (HodgeAtoms.sesDetIso haB hbB (f.baseChange B) (g.baseChange B) hfB hfgB hgB) r
        (((exteriorPower.baseChangeEquiv R U B a) ((1 : B) ⊗ₜ[R] x')) ⊗ₜ[B]
          ((exteriorPower.baseChangeEquiv R W B b) ((1 : B) ⊗ₜ[R] y'))),
      map_smul,
      TensorProduct.tmul_smul r (1 : B)
        (HodgeAtoms.sesDetIso ha hb f g hf hfg hg (x' ⊗ₜ[R] y')),
      LinearMapClass.map_smul_of_tower, ih]

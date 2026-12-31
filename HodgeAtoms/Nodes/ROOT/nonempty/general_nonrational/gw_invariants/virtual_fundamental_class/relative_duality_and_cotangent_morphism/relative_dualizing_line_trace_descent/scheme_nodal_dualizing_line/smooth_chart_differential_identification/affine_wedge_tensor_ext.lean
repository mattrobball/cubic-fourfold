module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_ses_determinant_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem wedge_tensor_tensor_ext {R N Q P D T : Type u} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [AddCommGroup P] [Module R P] [AddCommGroup D] [Module R D] [AddCommGroup T] [Module R T]
    (m : ℕ) (e : ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q)) ≃ₗ[R] P)
    (f g : P ⊗[R] D →ₗ[R] T)
    (hgen : ∀ (u : Fin m → N) (v : Fin 1 → Q) (d : D),
      f (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d) =
        g (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d)) : f = g := by
  apply TensorProduct.ext'
  intro p d
  obtain ⟨t, rfl⟩ := e.surjective p
  let l : ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q)) →ₗ[R] T :=
    (f.comp ((TensorProduct.mk R P D).flip d)).comp e.toLinearMap
  let r : ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q)) →ₗ[R] T :=
    (g.comp ((TensorProduct.mk R P D).flip d)).comp e.toLinearMap
  have hlr : l = r := by
    apply TensorProduct.ext'
    intro x y
    let lx : (⋀[R]^m N) →ₗ[R] T := l.comp ((TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q)).flip y)
    let rx : (⋀[R]^m N) →ₗ[R] T := r.comp ((TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q)).flip y)
    have hxy : lx = rx := by
      apply LinearMap.ext_on (exteriorPower.ιMulti_span R m N)
      rintro _ ⟨u, rfl⟩
      let ly : (⋀[R]^1 Q) →ₗ[R] T := l.comp (TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q) (ιMulti R m u))
      let ry : (⋀[R]^1 Q) →ₗ[R] T := r.comp (TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q) (ιMulti R m u))
      have huv : ly = ry := by
        apply LinearMap.ext_on (exteriorPower.ιMulti_span R 1 Q)
        rintro _ ⟨v, rfl⟩
        exact hgen u v d
      exact LinearMap.congr_fun huv y
    exact LinearMap.congr_fun hxy x
  exact LinearMap.congr_fun hlr t
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_wedge_tensor_tilde_hom_ext"]
theorem affine_wedge_tensor_tilde_hom_ext {R : CommRingCat.{u}}
    (N Q P D T : ModuleCat.{u} R) (m : ℕ)
    (e : ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q)) ≃ₗ[R] P)
    (t : tilde (ModuleCat.of R (P ⊗[R] D)) ⟶ tilde T)
    (g : P ⊗[R] D →ₗ[R] T)
    (hgen : ∀ (u : Fin m → N) (v : Fin 1 → Q) (d : D),
      t.val.app (op ⊤) (tilde.toOpen (ModuleCat.of R (P ⊗[R] D)) ⊤
        (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d)) =
      tilde.toOpen T ⊤ (g (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d))) :
    t = (tilde.functor R).map (ModuleCat.ofHom g) := by
  let F := tilde.functor R
  letI : F.Full := (tilde.fullyFaithfulFunctor (R := R)).full
  let h := F.preimage t
  have hgen' (u : Fin m → N) (v : Fin 1 → Q) (d : D) :
      h.hom (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d) =
        g (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d) := by
    apply (tilde.isoTop (R := R) T).toLinearEquiv.injective
    simp only [Iso.toLinearEquiv_apply, tilde.isoTop_hom]
    have hg := hgen u v d
    rw [← Functor.map_preimage F t] at hg
    have hm := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
      (R := R) (M := ModuleCat.of R (P ⊗[R] D)) (N := T)
      h ⊤ (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] d)
    exact hm.symm.trans hg
  have heq : h.hom = g := wedge_tensor_tensor_ext m e h.hom g hgen'
  rw [← Functor.map_preimage F t]
  exact congrArg F.map (ModuleCat.hom_ext heq)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.sheaf_dual_eval_iso"]
theorem sheaf_dual_eval_iso {X : Scheme.{u}} (N N' : X.Modules) (e : N ≅ N')
    (U : X.Opens) (x : Γ(N,U)) (ψ : Γ((ihom N).obj (𝟙_ X.Modules),U)) :
    ((ihom.ev N').app (𝟙_ X.Modules)).app U
      (Scheme.Modules.tmulRight N' (((pre e.inv).app (𝟙_ X.Modules)).app U ψ) (e.hom.app U x)) =
    ((ihom.ev N).app (𝟙_ X.Modules)).app U (Scheme.Modules.tmulRight N ψ x) := by
  have h := id_tensor_pre_app_comp_ev e.inv (𝟙_ X.Modules)
  have hs := congrArg (fun k : N' ⊗ ((ihom N).obj (𝟙_ X.Modules)) ⟶ 𝟙_ X.Modules =>
    k.app U (Scheme.Modules.tmulRight N' ψ (e.hom.app U x))) h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hs
  rw [← MonoidalCategory.id_tensorHom] at hs
  erw [sheafTensorHom_app_tmulRight U (𝟙 N') ((pre e.inv).app (𝟙_ X.Modules)) ψ _] at hs
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hs
  rw [← MonoidalCategory.tensorHom_id] at hs
  erw [sheafTensorHom_app_tmulRight U e.inv (𝟙 ((ihom N).obj (𝟙_ X.Modules))) ψ _] at hs
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hs
  have hc : e.inv.app U (e.hom.app U x) = x :=
    by
      have h := congrArg (fun k : N ⟶ N => k.app U x) e.hom_inv_id
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using h
  rw [hc] at hs
  exact hs
end HodgeAtoms

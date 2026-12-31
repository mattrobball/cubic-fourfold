module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Let `⋆` be the finite dual-basis product on `V ⊗ R` built from a nondegenerate form `B` and a
trilinear coefficient map `c`. If a linear automorphism `g` of `V` preserves `B` and `c`, and
`g ⊗ id` fixes `ε`, then every additive coefficient extraction `Φ` with `Φ (x ⊗ r) = f r • x`
intertwines `ε ⋆ (- ⊗ 1)` with `g`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.dual_product_commute"]
theorem restrictedFiniteDualProduct_coefficient_commute
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R) (g : V ≃ₗ[K] V)
    (hBg : ∀ x y, B (g x) (g y) = B x y)
    (hc : ∀ x y z, c (g x) (g y) (g z) = c x y z)
    (ε : V ⊗[K] R)
    (hε : ∀ G : V ⊗[K] R → V ⊗[K] R, (∀ (x : V) (r : R), G (x ⊗ₜ[K] r) = g x ⊗ₜ[K] r) →
      (∀ a b, G (a + b) = G a + G b) → G ε = ε)
    (f : R → K) (Φ : V ⊗[K] R → V) (hΦ : ∀ (x : V) (r : R), Φ (x ⊗ₜ[K] r) = f r • x)
    (hΦadd : ∀ a b, Φ (a + b) = Φ a + Φ b) (v : V) :
    letI : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
    g (Φ (restrictedFiniteDualProduct e B hB c ε (v ⊗ₜ[K] (1 : R)))) =
      Φ (restrictedFiniteDualProduct e B hB c ε (g v ⊗ₜ[K] (1 : R))) := by
  let _ : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R |>.symm
  let star := restrictedFiniteDualProduct e B hB c
  let bg : (R ⊗[K] V) →ₗ[R] (R ⊗[K] V) := LinearMap.baseChange R g.toLinearMap
  let G : (V ⊗[K] R) →ₗ[R] (V ⊗[K] R) :=
    flip.toLinearMap ∘ₗ bg ∘ₗ flip.symm.toLinearMap
  have hflip (x : V) (r : R) : flip (r ⊗ₜ[K] x) = x ⊗ₜ[K] r :=
    TensorProduct.comm_tmul K R V r x
  have hflipSymm (x : V) (r : R) : flip.symm (x ⊗ₜ[K] r) = r ⊗ₜ[K] x :=
    TensorProduct.comm_symm_tmul (R := K) (M := R) (N := V) r x
  have hG (t : V ⊗[K] R) : G t = LinearMap.rTensor R g.toLinearMap t := by
    induction t using TensorProduct.inductionOn with
    | tmul x r =>
      change flip (bg (flip.symm (x ⊗ₜ[K] r))) = g x ⊗ₜ[K] r
      rw [hflipSymm]
      change flip (r ⊗ₜ[K] g x) = _
      exact hflip _ _
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hBR (x y : R ⊗[K] V) : (B.baseChange R) (bg x) (bg y) = (B.baseChange R) x y := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul r x =>
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul r' y =>
        change (B.baseChange R) (r ⊗ₜ[K] g x) (r' ⊗ₜ[K] g y) = _
        simp only [LinearMap.BilinForm.baseChange_tmul, hBg]
  have hsep (w : R ⊗[K] V) (hw : ∀ z : V, (B.baseChange R) w ((1 : R) ⊗ₜ[K] z) = 0) : w = 0 := by
    let d := B.flip.dualBasis hB.flip e
    have hdual : B.dualBasis hB d = e := B.dualBasis_dualBasis_flip hB e
    have hcoord (v : V) (i : I) : e.repr v i = B v (d i) := by
      rw [← hdual]
      exact LinearMap.BilinForm.dualBasis_repr_apply hB d v i
    have hrepr (x : R ⊗[K] V) (i : I) :
        (e.baseChange R).repr x i = (B.baseChange R) x ((1 : R) ⊗ₜ[K] d i) := by
      induction x using TensorProduct.inductionOn with
      | tmul r v =>
        rw [Module.Basis.baseChange_repr_tmul, LinearMap.BilinForm.baseChange_tmul, mul_one,
          hcoord]
      | add x y hx hy => simp [hx, hy]
    apply (e.baseChange R).repr.injective
    ext i
    rw [hrepr, hw]
    simp
  have hpair (α β : V) :
      star (g α ⊗ₜ[K] (1 : R)) (g β ⊗ₜ[K] (1 : R)) = G (star (α ⊗ₜ[K] 1) (β ⊗ₜ[K] 1)) := by
    apply flip.symm.injective
    rw [← sub_eq_zero]
    apply hsep
    intro z
    obtain ⟨z, rfl⟩ := g.surjective z
    have h1 := restrictedFiniteDualProduct_pairing_arbitrary e B hB c (g α) (g β) (g z)
    have h2 := restrictedFiniteDualProduct_pairing_arbitrary e B hB c α β z
    have hGs (t : V ⊗[K] R) : flip.symm (G t) = bg (flip.symm t) := by simp [G]
    have hz : (1 : R) ⊗ₜ[K] g z = bg ((1 : R) ⊗ₜ[K] z) := rfl
    rw [map_sub, LinearMap.sub_apply, hGs, hz, hBR, sub_eq_zero, ← hz]
    exact h1.trans ((hc α β z).trans h2.symm)
  have hnat (i : I) : ((e.baseChange R).map flip) i = e i ⊗ₜ[K] (1 : R) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    exact hflip _ _
  have hstar (a b : V ⊗[K] R) : star (G a) (G b) = G (star a b) := by
    have hL : star.compl₁₂ G G = star.compr₂ G := by
      refine ((e.baseChange R).map flip).ext fun i => ((e.baseChange R).map flip).ext fun j => ?_
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, hnat]
      rw [hG, hG]
      exact hpair (e i) (e j)
    exact LinearMap.congr_fun (LinearMap.congr_fun hL a) b
  have hcoef (t : V ⊗[K] R) : g (Φ t) = Φ (G t) := by
    rw [hG]
    induction t using TensorProduct.inductionOn with
    | tmul x r =>
      rw [LinearMap.rTensor_tmul, hΦ, map_smul, LinearEquiv.coe_coe, hΦ]
    | add a b ha hb => rw [hΦadd, map_add, ha, hb, map_add, hΦadd]
  have hv : G (v ⊗ₜ[K] (1 : R)) = g v ⊗ₜ[K] (1 : R) := by
    rw [hG]; rfl
  have hεG : G ε = ε := hε G (fun x r => (hG _).trans (LinearMap.rTensor_tmul _ _ _ _))
    (fun a b => map_add G a b)
  rw [hcoef]
  change Φ (G (star ε _)) = Φ (star ε _)
  rw [← hstar, hεG, hv]

end HodgeAtoms

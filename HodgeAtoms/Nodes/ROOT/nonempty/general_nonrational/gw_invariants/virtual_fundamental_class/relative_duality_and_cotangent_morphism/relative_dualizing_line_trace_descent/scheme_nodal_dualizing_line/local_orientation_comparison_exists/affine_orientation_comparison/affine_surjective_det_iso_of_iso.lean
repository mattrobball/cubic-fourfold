module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u

namespace HodgeAtoms

/-- With zero kernel rank, the short exact sequence wedge formula reduces to the
wedge of the given lifts after transport to the quotient degree. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso.0.HodgeAtoms.sesDetIso_zeroRank_wedge"]
theorem sesDetIso_zeroRank_wedge {A U V W : Type u} [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [Module.Finite A U] [Module.Projective A U]
    [Module.Finite A W] [Module.Projective A W] {m n : ℕ} (hm : m = 0) (η : m + n = n)
    (hU : ∀ p, Module.rankAtStalk (R := A) U p = m)
    (hW : ∀ p, Module.rankAtStalk (R := A) W p = n)
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (w : Fin n → W) (v : Fin n → V) (hv : ∀ j, g (v j) = w j) :
    LinearEquiv.ofEq _ _ (congrArg (fun k => (⋀[A]^k V)) η)
      (sesDetIso hU hW f g hf hfg hg (ιMulti A m (fun _ => (0 : U)) ⊗ₜ[A] ιMulti A n w)) =
      ιMulti A n v := by
  rw [sesDetIso_lift_formula hU hW f g hf hfg hg _ w v hv]
  have hcast : ∀ {a b : ℕ} (h : a = b) (z : Fin a → V),
      LinearEquiv.ofEq _ _ (congrArg (fun k => (⋀[A]^k V)) h) (ιMulti A a z) =
        ιMulti A b (z ∘ Fin.cast h.symm) := by
    intro a b h z
    subst h
    rfl
  rw [hcast η]
  congr 1
  subst m
  funext j
  have hidx : Fin.cast η.symm j = Fin.natAdd 0 j :=
    Fin.ext (by rw [Fin.val_cast, Fin.val_natAdd, Nat.zero_add])
  rw [Function.comp_apply, hidx, Fin.append_right]

/-- Transport of a pure tensor of functionals along two inverse dual maps evaluates
on the forward image of a pure tensor by multiplying its two evaluations. -/
private theorem dualDistribEquiv_cast_eval {A U V W X : Type u} [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [AddCommGroup X] [Module A X]
    [Module.Finite A U] [Module.Projective A U] [Module.Finite A V] [Module.Projective A V]
    (e : U ⊗[A] V ≃ₗ[A] W) (c : W ≃ₗ[A] X)
    (α : Module.Dual A U) (β : Module.Dual A V) (x : U) (y : V) :
    ((c.dualMap ≪≫ₗ e.dualMap ≪≫ₗ (TensorProduct.dualDistribEquiv A U V).symm).symm
      (α ⊗ₜ[A] β)) (c (e (x ⊗ₜ[A] y))) = β y * α x := by
  simpa only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.dualMap_symm,
    LinearEquiv.dualMap_apply, LinearMap.comp_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_symm] using TensorProduct.dualDistribEquiv_tmul_tmul α β x y

/-- Inverse transport on the dual of an exterior power evaluates on wedges via their
preimages under the module isomorphism. If the lift is the image of a tensor with
fixed left factor, the transported functional is the right functional scaled by
its left evaluation. -/
private theorem exteriorPower_dual_wedge_eval {A U W : Type u} [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
    [Module.Finite A U] [Module.Projective A U]
    {P Q : ModuleCat.{u} A} (τ : P ≅ Q) (n : ℕ)
    [Module.Finite A (⋀[A]^n Q)] [Module.Projective A (⋀[A]^n Q)]
    (e : U ⊗[A] (⋀[A]^n Q) ≃ₗ[A] W) (c : W ≃ₗ[A] (⋀[A]^n P)) (x : U)
    (h : ∀ w : Fin n → Q,
      c (e (x ⊗ₜ[A] ιMulti A n w)) = ιMulti A n (τ.inv.hom ∘ w))
    (α : Module.Dual A U) (β : Module.Dual A (⋀[A]^n Q)) :
    (τ.toLinearEquiv.exteriorPower n).symm.dualMap
      ((c.dualMap ≪≫ₗ e.dualMap ≪≫ₗ
        (TensorProduct.dualDistribEquiv A U (⋀[A]^n Q)).symm).symm (α ⊗ₜ[A] β)) =
      (α x) • β := by
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span A n Q)
  intro w
  have hw : (τ.toLinearEquiv.exteriorPower n).symm (ιMulti A n w) =
      ιMulti A n (τ.inv.hom ∘ w) := by
    rw [LinearEquiv.exteriorPower_symm, LinearEquiv.exteriorPower_apply_ιMulti]
    rfl
  rw [LinearEquiv.dualMap_apply, hw, ← h w,
    dualDistribEquiv_cast_eval, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- A linear map out of a tensor product is determined by its values on tensors
whose left factor lies in a spanning set and whose right factor is the inverse
image of a pure tensor under a linear equivalence. -/
private theorem tensor_ext_span_of_equiv {A U V W X Y : Type u} [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [AddCommGroup X] [Module A X]
    [AddCommMonoid Y] [Module A Y] (c : V ≃ₗ[A] W ⊗[A] X)
    {s : Set U} (hs : Submodule.span A s = ⊤) (f g : U ⊗[A] V →ₗ[A] Y)
    (h : ∀ x ∈ s, ∀ w y, f (x ⊗ₜ[A] c.symm (w ⊗ₜ[A] y)) =
      g (x ⊗ₜ[A] c.symm (w ⊗ₜ[A] y))) : f = g := by
  apply TensorProduct.ext'
  intro x v
  have hx : x ∈ Submodule.span A s := by
    rw [hs]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have heq (z : W ⊗[A] X) : f (x ⊗ₜ[A] c.symm z) = g (x ⊗ₜ[A] c.symm z) := by
      let f' := f.comp ((TensorProduct.mk A U V x).comp c.symm.toLinearMap)
      let g' := g.comp ((TensorProduct.mk A U V x).comp c.symm.toLinearMap)
      have hfg : f' = g' := TensorProduct.ext' (h x hx)
      exact LinearMap.congr_fun hfg z
    simpa only [LinearEquiv.symm_apply_apply] using heq (c v)
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [TensorProduct.add_tmul, map_add, map_add, ih₁, ih₂]
  | smul a x _ ih => rw [← TensorProduct.smul_tmul', map_smul, map_smul, ih]

/-- The determinant isomorphism of a termwise-surjective quasi-isomorphism which
is a complex isomorphism is the termwise exterior-power isomorphism in degree
zero tensored with the dual of the inverse of the termwise exterior-power
isomorphism in degree minus one. Proved by the kernel-first wedge formula
`affineSurjectiveTwoTermDetIso_tmul` and `sesDetIso_lift_formula`, using that
the kernel of an isomorphism is zero. -/
@[blueprint "affine_surjective_det_iso_of_iso"]
theorem affineSurjectiveTwoTermDetIso_of_iso {A : Type u} [CommRing A] {K L : CochainComplex (ModuleCat.{u} A) ℤ} {d : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K d (d - 1))
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L d (d - 1)) (e : K ≅ L)
    (hs0 : Function.Surjective (e.hom.f 0).hom) (hs1 : Function.Surjective (e.hom.f (-1)).hom) :
    HodgeAtoms.affineSurjectiveTwoTermDetIso hK hL e.hom hs0 hs1 =
      TensorProduct.congr ((HomologicalComplex.Hom.isoApp e 0).toLinearEquiv.exteriorPower d)
        (((HomologicalComplex.Hom.isoApp e (-1)).toLinearEquiv.exteriorPower (d - 1)).symm.dualMap) := by
  by_cases hA : Subsingleton A
  · letI := hA
    apply LinearEquiv.ext
    intro x
    have hx : x = 0 := by
      calc x = (1 : A) • x := (one_smul A x).symm
        _ = 0 := by rw [Subsingleton.elim (1 : A) (0 : A)]; exact zero_smul A x
    rw [hx, map_zero, map_zero]
  letI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  let M := LinearMap.ker (e.hom.f (-1)).hom
  have hker := HodgeAtoms.affineSurjectiveTwoTermKernel hK hL e.hom hs0 hs1
  have htmul := HodgeAtoms.affineSurjectiveTwoTermDetIso_tmul hK hL e.hom hs0 hs1
  dsimp only at htmul
  -- The tensor formula is stated at this particular rank witness.
  let m := Classical.choose hker.2.2.2.2
  have hspec : m + d = d ∧ m + (d - 1) = d - 1 ∧
      ∀ p, Module.rankAtStalk (R := A) M p = m := Classical.choose_spec hker.2.2.2.2
  obtain ⟨hspec1, hspec21, hspec22⟩ := hspec
  have hm0 : m = 0 := by omega
  letI : Module.Finite A M := hker.1
  letI : Module.Projective A M := hker.2.1
  letI : Module.Finite A (L.X 0) := hL.finite₀
  letI : Module.Projective A (L.X 0) := hL.projective₀
  letI : Module.Finite A (L.X (-1)) := hL.finite₁
  letI : Module.Projective A (L.X (-1)) := hL.projective₁
  let w0 := HodgeAtoms.sesDetIso hspec22 hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype)
    (e.hom.f 0).hom hker.2.2.1 hker.2.2.2.1 hs0
  let w1 := HodgeAtoms.sesDetIso hspec22 hL.rank₁ M.subtype (e.hom.f (-1)).hom
    Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs1
  let cast0 : (⋀[A]^(m + d) (K.X 0)) ≃ₗ[A] (⋀[A]^d (K.X 0)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X 0))) hspec1)
  let cast1 : (⋀[A]^(m + (d - 1)) (K.X (-1))) ≃ₗ[A] (⋀[A]^(d - 1) (K.X (-1))) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X (-1)))) hspec21)
  let Φ : Module.Dual A (⋀[A]^(d - 1) (K.X (-1))) ≃ₗ[A]
      (Module.Dual A (⋀[A]^m M)) ⊗[A] (Module.Dual A (⋀[A]^(d - 1) (L.X (-1)))) :=
    cast1.dualMap ≪≫ₗ w1.dualMap ≪≫ₗ
      (TensorProduct.dualDistribEquiv A (⋀[A]^m M) (⋀[A]^(d - 1) (L.X (-1)))).symm
  have hu_cast (v : Fin d → K.X 0) :
      cast0 (w0 (ιMulti A m (fun _ => (0 : M)) ⊗ₜ[A]
        ιMulti A d ((e.hom.f 0).hom ∘ v))) = ιMulti A d v :=
    sesDetIso_zeroRank_wedge hm0 hspec1 hspec22 hL.rank₀ _ _
      hker.2.2.1 hker.2.2.2.1 hs0 _ v (fun _ => rfl)
  have hw1_cast (w' : Fin (d - 1) → L.X (-1)) (v' : Fin (d - 1) → K.X (-1))
      (hv' : ∀ j, (e.hom.f (-1)).hom (v' j) = w' j) :
      cast1 (w1 (ιMulti A m (fun _ => (0 : M)) ⊗ₜ[A] ιMulti A (d - 1) w')) =
        ιMulti A (d - 1) v' :=
    sesDetIso_zeroRank_wedge hm0 hspec21 hspec22 hL.rank₁ _ _ Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs1 w' v' hv'
  have hLift (w : Fin (d - 1) → L.X (-1)) :
      cast1 (w1 (ιMulti A m (fun _ => (0 : M)) ⊗ₜ[A] ιMulti A (d - 1) w)) =
        ιMulti A (d - 1) ((HomologicalComplex.Hom.isoApp e (-1)).inv.hom ∘ w) := by
    refine hw1_cast w _ (fun j => ?_)
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.Hom.isoApp e (-1)).inv_hom_id) (w j)
    rw [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  have hdualEval := exteriorPower_dual_wedge_eval (HomologicalComplex.Hom.isoApp e (-1)) (d - 1) w1 cast1
    (ιMulti A m (fun _ => (0 : M))) hLift
  apply LinearEquiv.toLinearMap_injective
  refine tensor_ext_span_of_equiv Φ (exteriorPower.ιMulti_span A d (K.X 0))
    (affineSurjectiveTwoTermDetIso hK hL e.hom hs0 hs1).toLinearMap
    (TensorProduct.congr ((HomologicalComplex.Hom.isoApp e 0).toLinearEquiv.exteriorPower d)
      (((HomologicalComplex.Hom.isoApp e (-1)).toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toLinearMap ?_
  rintro _ ⟨v, rfl⟩ α β
  let x₀ := ιMulti A m (fun _ => (0 : M))
  let z₀ := ιMulti A d ((e.hom.f 0).hom ∘ v)
  change affineSurjectiveTwoTermDetIso hK hL e.hom hs0 hs1
      (ιMulti A d v ⊗ₜ[A] Φ.symm (α ⊗ₜ[A] β)) =
    TensorProduct.congr ((HomologicalComplex.Hom.isoApp e 0).toLinearEquiv.exteriorPower d)
      (((HomologicalComplex.Hom.isoApp e (-1)).toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)
      (ιMulti A d v ⊗ₜ[A] Φ.symm (α ⊗ₜ[A] β))
  have hleft : affineSurjectiveTwoTermDetIso hK hL e.hom hs0 hs1
      (ιMulti A d v ⊗ₜ[A] Φ.symm (α ⊗ₜ[A] β)) = (α x₀) • (z₀ ⊗ₜ[A] β) := by
    calc
      _ = affineSurjectiveTwoTermDetIso hK hL e.hom hs0 hs1
          (cast0 (w0 (x₀ ⊗ₜ[A] z₀)) ⊗ₜ[A] Φ.symm (α ⊗ₜ[A] β)) :=
        congrArg (fun y => affineSurjectiveTwoTermDetIso hK hL e.hom hs0 hs1
          (y ⊗ₜ[A] Φ.symm (α ⊗ₜ[A] β))) (hu_cast v).symm
      _ = _ := htmul x₀ z₀ α β
  have hz₀ : ιMulti A d ((HomologicalComplex.Hom.isoApp e 0).toLinearEquiv ∘ v) = z₀ := by
    rfl
  rw [hleft, TensorProduct.congr_tmul, LinearEquiv.exteriorPower_apply_ιMulti, hz₀, hdualEval α β,
    TensorProduct.tmul_smul]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.ses_det_iso_zero_quotient_wedge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso_congr
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
private theorem zero_dual_gen {A W : Type u} [CommRing A]
    [AddCommGroup W] [Module A W] (β : Module.Dual A (⋀[A]^0 W)) :
    β = (β (ιMulti A 0 (fun _ => (0 : W)))) • (exteriorPower.zeroEquiv A W).toLinearMap := by
  apply LinearMap.ext
  intro z
  have hz : z = (exteriorPower.zeroEquiv A W z) • (ιMulti A 0 (fun _ => (0 : W))) := by
    calc
      z = (exteriorPower.zeroEquiv A W).symm (exteriorPower.zeroEquiv A W z) :=
        ((exteriorPower.zeroEquiv A W).symm_apply_apply z).symm
      _ = _ := by
        rw [exteriorPower.zeroEquiv_symm_apply]
        congr 1
  calc
    β z = β ((exteriorPower.zeroEquiv A W z) • (ιMulti A 0 (fun _ => (0 : W)))) :=
      congrArg β hz
    _ = _ := by simp only [map_smul, smul_eq_mul, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]; ring


set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.surjDet_zeroTarget_contraction"]
theorem surjDet_zeroTarget_contraction
    {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ 0)
    (f : K ⟶ L) [QuasiIso f] (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom) :
    let M := LinearMap.ker (f.f (-1)).hom
    let h := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite A M := h.1
    letI : Module.Projective A M := h.2.1
    let m := Classical.choose h.2.2.2.2
    let hspec := Classical.choose_spec h.2.2.2.2
    letI := hL.finite₀
    letI := hL.projective₀
    letI := hL.finite₁
    letI := hL.projective₁
    let w₀ := sesDetIso hspec.2.2 hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
      h.2.2.1 h.2.2.2.1 hs₀
    let w₁ := sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
    let cast₀ : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(m + l₀) (K.X 0)) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X 0))) hspec.1.symm)
    let cast₁ : (⋀[A]^(m + 0) (K.X (-1))) ≃ₗ[A] (⋀[A]^k₁ (K.X (-1))) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X (-1)))) hspec.2.1)
    letI := exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
    letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
    let β₀ : Module.Dual A (⋀[A]^0 (L.X (-1))) := (exteriorPower.zeroEquiv A (L.X (-1))).toLinearMap
    ∀ (u : Fin m → M) (z : ⋀[A]^l₀ (L.X 0))
      (ψ : Module.Dual A (⋀[A]^k₁ (K.X (-1)))),
      affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
        (cast₀.symm (w₀ (ιMulti A m u ⊗ₜ[A] z)) ⊗ₜ[A] ψ) =
      ψ (cast₁ (ιMulti A m (M.subtype ∘ u))) • (z ⊗ₜ[A] β₀) := by
  dsimp only
  intro u z ψ
  let M := LinearMap.ker (f.f (-1)).hom
  let h := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
  letI : Module.Finite A M := h.1
  letI : Module.Projective A M := h.2.1
  let m := Classical.choose h.2.2.2.2
  let hspec := Classical.choose_spec h.2.2.2.2
  letI := hL.finite₀
  letI := hL.projective₀
  letI := hL.finite₁
  letI := hL.projective₁
  letI := exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
  letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
  let w₀ := sesDetIso hspec.2.2 hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
      h.2.2.1 h.2.2.2.1 hs₀
  let w₁ := sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  let cast₀ : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(m + l₀) (K.X 0)) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X 0))) hspec.1.symm)
  let cast₁ : (⋀[A]^(m + 0) (K.X (-1))) ≃ₗ[A] (⋀[A]^k₁ (K.X (-1))) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[A]^n (K.X (-1)))) hspec.2.1)
  let β₀ : Module.Dual A (⋀[A]^0 (L.X (-1))) := (exteriorPower.zeroEquiv A (L.X (-1))).toLinearMap
  let D := cast₁.dualMap ≪≫ₗ w₁.dualMap ≪≫ₗ
    (TensorProduct.dualDistribEquiv A (⋀[A]^m M) (⋀[A]^0 (L.X (-1)))).symm
  have hpure (α : Module.Dual A (⋀[A]^m M)) (β : Module.Dual A (⋀[A]^0 (L.X (-1)))) :
      affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
        (cast₀.symm (w₀ (ιMulti A m u ⊗ₜ[A] z)) ⊗ₜ[A] D.symm (α ⊗ₜ[A] β)) =
      (D.symm (α ⊗ₜ[A] β)) (cast₁ (ιMulti A m (M.subtype ∘ u))) • (z ⊗ₜ[A] β₀) := by
    have ht := affineSurjectiveTwoTermDetIso_tmul hK hL f hs₀ hs₁ (ιMulti A m u) z α β
    have he := sesDetIso_zeroQuotient_dual_wedge_eval hspec.2.2 hL.rank₁ M.subtype
      (f.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁ cast₁ α β u
    have hb := zero_dual_gen β
    change (D.symm (α ⊗ₜ[A] β)) (cast₁ (ιMulti A m (M.subtype ∘ u))) =
      β (ιMulti A 0 (fun _ => (0 : L.X (-1)))) * α (ιMulti A m u) at he
    calc
      _ = (α (ιMulti A m u)) • (z ⊗ₜ[A] β) := ht
      _ = (β (ιMulti A 0 (fun _ => (0 : L.X (-1)))) * α (ιMulti A m u)) •
          (z ⊗ₜ[A] β₀) := by
        rw [hb, TensorProduct.tmul_smul, smul_smul, mul_comm]
        simp only [LinearMap.smul_apply, smul_eq_mul, LinearEquiv.coe_toLinearMap,
          exteriorPower.zeroEquiv_ιMulti, mul_one]
        rfl
      _ = _ := by rw [he]
  have hall (q : Module.Dual A (⋀[A]^m M) ⊗[A] Module.Dual A (⋀[A]^0 (L.X (-1)))) :
      affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
        (cast₀.symm (w₀ (ιMulti A m u ⊗ₜ[A] z)) ⊗ₜ[A] D.symm q) =
      (D.symm q) (cast₁ (ιMulti A m (M.subtype ∘ u))) • (z ⊗ₜ[A] β₀) := by
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, add_smul, hx, hy]
    | tmul α β => exact hpure α β
  simpa only [LinearEquiv.symm_apply_apply] using hall (D ψ)
private theorem exterior_cast_wedge {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    {m n : ℕ} (h : m = n) (u : Fin n → M) :
    (LinearEquiv.ofEq (⋀[A]^m M) (⋀[A]^n M) (congrArg (fun k => ⋀[A]^k M) h))
      (ιMulti A m (fun i => u (Fin.cast h i))) = ιMulti A n u := by
  cases h
  rfl

private theorem exterior_cast_trans {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    {a b c : ℕ} (h₁ : a = b) (h₂ : a = c) (h₃ : c = b) (z : ⋀[A]^c M) :
    (LinearEquiv.ofEq (⋀[A]^a M) (⋀[A]^b M) (congrArg (fun k => ⋀[A]^k M) h₁)).symm
      ((LinearEquiv.ofEq (⋀[A]^c M) (⋀[A]^b M) (congrArg (fun k => ⋀[A]^k M) h₃)) z) =
    (LinearEquiv.ofEq (⋀[A]^a M) (⋀[A]^c M) (congrArg (fun k => ⋀[A]^k M) h₂)).symm z := by
  cases h₂
  cases h₃
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.surjDet_zeroTarget_standard"]
theorem surjDet_zeroTarget_standard
    {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L 1 0)
    (f : K ⟶ L) [QuasiIso f] (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom) [Subsingleton (L.X (-1))]
    (hd : Function.Injective (K.d (-1) 0).hom)
    (hex : Function.Exact (K.d (-1) 0).hom (f.f 0).hom) (hdegree : k₀ = k₁ + 1) :
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hL.finite₀
    letI := hL.projective₀
    let w := sesDetIso hK.rank₁ hL.rank₀ (K.d (-1) 0).hom (f.f 0).hom hd hex hs₀
    let cast : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(k₁ + 1) (K.X 0)) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X 0))) hdegree)
    let β : Module.Dual A (⋀[A]^0 (L.X (-1))) := (exteriorPower.zeroEquiv A (L.X (-1))).toLinearMap
    ∀ (u : Fin k₁ → K.X (-1)) (z : ⋀[A]^1 (L.X 0))
      (ψ : Module.Dual A (⋀[A]^k₁ (K.X (-1)))),
      affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁ (cast.symm (w (ιMulti A k₁ u ⊗ₜ[A] z)) ⊗ₜ[A] ψ) =
        ψ (ιMulti A k₁ u) • (z ⊗ₜ[A] β) := by
  intro w cast β u z ψ
  letI := hK.finite₁
  letI := hK.projective₁
  letI := hL.finite₀
  letI := hL.projective₀
  let M := LinearMap.ker (f.f (-1)).hom
  let h := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
  letI : Module.Finite A M := h.1
  letI : Module.Projective A M := h.2.1
  let m := Classical.choose h.2.2.2.2
  let hspec := Classical.choose_spec h.2.2.2.2
  have hm : m = k₁ := by omega
  have hzero : (f.f (-1)).hom = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  have htop : LinearMap.ker (f.f (-1)).hom = ⊤ := LinearMap.ker_eq_top.mpr hzero
  have hbij : Function.Bijective M.subtype := by
    constructor
    · exact Subtype.val_injective
    · intro x
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hzero]
      rfl
  let e : M ≃ₗ[A] K.X (-1) := LinearEquiv.ofBijective M.subtype hbij
  let v : Fin m → M := fun i => e.symm (u (Fin.cast hm i))
  let w₀ := sesDetIso hspec.2.2 hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
    h.2.2.1 h.2.2.2.1 hs₀
  let cast₀ : (⋀[A]^k₀ (K.X 0)) ≃ₗ[A] (⋀[A]^(m + 1) (K.X 0)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X 0))) hspec.1.symm)
  let cast₁ : (⋀[A]^(m + 0) (K.X (-1))) ≃ₗ[A] (⋀[A]^k₁ (K.X (-1))) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n => (⋀[A]^n (K.X (-1)))) hspec.2.1)
  have hW : cast.symm (w (ιMulti A k₁ u ⊗ₜ[A] z)) =
      cast₀.symm (w₀ (ιMulti A m v ⊗ₜ[A] z)) := by
    have h1 : (K.d (-1) 0).hom.comp e.toLinearMap =
        (LinearMap.id : K.X 0 →ₗ[A] K.X 0).comp ((K.d (-1) 0).hom.comp M.subtype) := by
      ext x
      rfl
    have h2 : (f.f 0).hom.comp (LinearMap.id : K.X 0 →ₗ[A] K.X 0) =
        (LinearMap.id : L.X 0 →ₗ[A] L.X 0).comp (f.f 0).hom := by
      ext x
      rfl
    have hc := sesDetIso_congrMapCast hm rfl hspec.2.2 hL.rank₀ hK.rank₁ hL.rank₀
      ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom h.2.2.1 h.2.2.2.1 hs₀
      (K.d (-1) 0).hom (f.f 0).hom hd hex hs₀
      e (LinearEquiv.refl A (K.X 0)) (LinearEquiv.refl A (L.X 0)) h1 h2
      (ιMulti A m v) z
    have hfun : e.toLinearMap ∘ v = (fun i => u (Fin.cast hm i)) := by
      funext i
      exact e.apply_symm_apply _
    have he : (LinearEquiv.ofEq (⋀[A]^m (K.X (-1))) (⋀[A]^k₁ (K.X (-1)))
        (congrArg (fun k => ⋀[A]^k (K.X (-1))) hm))
        (exteriorPower.map m e.toLinearMap (ιMulti A m v)) = ιMulti A k₁ u := by
      rw [exteriorPower.map_apply_ιMulti, hfun]
      exact exterior_cast_wedge hm u
    simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_toLinearMap,
      exteriorPower.map_id, LinearMap.id_apply] at hc
    rw [he] at hc
    have hc' := congrArg cast.symm hc
    have hcast := exterior_cast_trans hdegree hspec.1.symm (congrArg (fun k => k + 1) hm)
      (w₀ (ιMulti A m v ⊗ₜ[A] z))
    exact hc'.trans hcast
  have heval : cast₁ (ιMulti A m (M.subtype ∘ v)) = ιMulti A k₁ u := by
    have hfun : M.subtype ∘ v = (fun i => u (Fin.cast hm i)) := by
      funext i
      change e (e.symm (u (Fin.cast hm i))) = _
      exact e.apply_symm_apply _
    rw [hfun]
    dsimp only [cast₁]
    simpa only [Nat.add_zero] using exterior_cast_wedge hm u
  have hc := surjDet_zeroTarget_contraction hK hL f hs₀ hs₁ v z ψ
  change affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
      (cast₀.symm (w₀ (ιMulti A m v ⊗ₜ[A] z)) ⊗ₜ[A] ψ) =
    ψ (cast₁ (ιMulti A m (M.subtype ∘ v))) • (z ⊗ₜ[A] β) at hc
  rw [← hW, heval] at hc
  exact hc
private theorem exterior_map_cast {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {a b : ℕ} (h : a = b) (f : M →ₗ[A] N)
    (x : ⋀[A]^b M) :
    exteriorPower.map a f ((LinearEquiv.ofEq (⋀[A]^b M) (⋀[A]^a M)
      (congrArg (fun k => ⋀[A]^k M) h.symm)) x) =
    (LinearEquiv.ofEq (⋀[A]^a N) (⋀[A]^b N) (congrArg (fun k => ⋀[A]^k N) h)).symm
      (exteriorPower.map b f x) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.surjDet_zeroTarget_conjugate"]
theorem surjDet_zeroTarget_conjugate
    {A : Type u} [CommRing A] [Nontrivial A]
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L 1 0)
    (f : K ⟶ L) [QuasiIso f] (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom) [Subsingleton (L.X (-1))]
    (hd : Function.Injective (K.d (-1) 0).hom)
    (hex : Function.Exact (K.d (-1) 0).hom (f.f 0).hom) (hdegree : k₀ = k₁ + 1)
    (N E Q : ModuleCat.{u} A) [Module.Finite A N] [Module.Projective A N]
    [Module.Finite A Q] [Module.Projective A Q]
    (hN : ∀ p, Module.rankAtStalk (R := A) N p = k₁)
    (hQ : ∀ p, Module.rankAtStalk (R := A) Q p = 1)
    (a : N →ₗ[A] E) (b : E →ₗ[A] Q)
    (ha : Function.Injective a) (hab : Function.Exact a b) (hb : Function.Surjective b)
    (eN : N ≃ₗ[A] K.X (-1)) (eE : E ≃ₗ[A] K.X 0) (eQ : Q ≃ₗ[A] L.X 0)
    (h1 : (K.d (-1) 0).hom.comp eN.toLinearMap = eE.toLinearMap.comp a)
    (h2 : (f.f 0).hom.comp eE.toLinearMap = eQ.toLinearMap.comp b) :
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hL.finite₀
    letI := hL.projective₀
    let w := sesDetIso hN hQ a b ha hab hb
    let β : Module.Dual A (⋀[A]^0 (L.X (-1))) := (exteriorPower.zeroEquiv A (L.X (-1))).toLinearMap
    ∀ (u : Fin k₁ → N) (z : ⋀[A]^1 Q) (ψ : Module.Dual A (⋀[A]^k₁ (K.X (-1)))),
      affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
        (exteriorPower.map k₀ eE.toLinearMap
          ((LinearEquiv.ofEq (⋀[A]^(k₁+1) E) (⋀[A]^k₀ E)
            (congrArg (fun k => ⋀[A]^k E) hdegree.symm)) (w (ιMulti A k₁ u ⊗ₜ[A] z))) ⊗ₜ[A] ψ) =
      ψ (exteriorPower.map k₁ eN.toLinearMap (ιMulti A k₁ u)) •
        (exteriorPower.map 1 eQ.toLinearMap z ⊗ₜ[A] β) := by
  intro w β u z ψ
  letI := hK.finite₁
  letI := hK.projective₁
  letI := hL.finite₀
  letI := hL.projective₀
  have hc := surjDet_zeroTarget_standard hK hL f hs₀ hs₁ hd hex hdegree
    (fun i => eN (u i)) (exteriorPower.map 1 eQ.toLinearMap z) ψ
  have hn := sesDetIso_congrMap hN hQ hK.rank₁ hL.rank₀ a b ha hab hb
    (K.d (-1) 0).hom (f.f 0).hom hd hex hs₀ eN eE eQ h1 h2 (ιMulti A k₁ u) z
  have he : exteriorPower.map k₁ eN.toLinearMap (ιMulti A k₁ u) =
      ιMulti A k₁ (fun i => eN (u i)) := exteriorPower.map_apply_ιMulti eN.toLinearMap u
  rw [← he] at hc
  rw [hn] at hc
  rw [← exterior_map_cast hdegree eE.toLinearMap (w (ιMulti A k₁ u ⊗ₜ[A] z))] at hc
  exact hc
end HodgeAtoms

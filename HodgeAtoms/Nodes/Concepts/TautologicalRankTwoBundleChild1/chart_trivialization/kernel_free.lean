module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.Grassmannian.Chart.Basic

public section

universe u

open Module Module.Grassmannian
open scoped TensorProduct

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

variable (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]

/-- The kernel of the universal chart quotient `A ⊗[𝕜] V → A ⊗[𝕜] 𝕜ᵏ` is free of rank `2`. -/
@[blueprint "grassmannian_chart_universal_kernel_free"]
theorem grassmannianChartUniversalKernel_free
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (a : Fin (Module.finrank 𝕜 V - 2) → V) :
    Nonempty
      ((ULift.{u} (Fin 2) →₀ ChartAlgebra 𝕜 a) ≃ₗ[ChartAlgebra 𝕜 a]
        LinearMap.ker
          ((ChartAlgebra.universalLinearMap 𝕜 a).liftBaseChange (ChartAlgebra 𝕜 a))) := by
  classical
  let A := ChartAlgebra 𝕜 a
  let ψ := ChartAlgebra.universalLinearMap 𝕜 a
  let φ := ψ.liftBaseChange A
  have hψ (i) : ψ (a i) = Pi.single i 1 :=
    ChartAlgebra.universalLinearMap_apply_self 𝕜 a i
  change Nonempty ((ULift.{u} (Fin 2) →₀ A) ≃ₗ[A] LinearMap.ker φ)
  by_cases hindep : LinearIndependent 𝕜 a
  · let W : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range a)
    have hW : Module.finrank 𝕜 W = Module.finrank 𝕜 V - 2 := by
      simpa [W, Fintype.card_fin] using finrank_span_eq_card (b := a) hindep
    obtain ⟨Q, hQ⟩ := W.exists_isCompl
    have hQfin : Module.finrank 𝕜 Q = 2 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hQ
      rw [hW] at hsum
      exact Nat.add_left_cancel (hsum.trans (Nat.sub_add_cancel hV).symm)
    have : Module.Finite 𝕜 Q := Module.finite_of_finrank_pos (by rw [hQfin]; decide)
    let bW : Basis (Fin (Module.finrank 𝕜 V - 2)) 𝕜 W := Basis.span hindep
    let bQ : Basis (Fin 2) 𝕜 Q := Module.finBasisOfFinrankEq 𝕜 Q hQfin
    let b0 := bQ.prod bW
    let eQW := Q.prodEquivOfIsCompl W hQ.symm
    let b := b0.map eQW
    have hb_inr (j) : b (Sum.inr j) = a j := by
      simp only [b, b0, eQW, Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
      simp [bW]
      exact Basis.coe_span_apply hindep j
    let Φ (l : Fin 2) : Fin (Module.finrank 𝕜 V - 2) → A := ψ (b (Sum.inl l))
    let g (l : Fin 2) : A ⊗[𝕜] V :=
      (1 : A) ⊗ₜ[𝕜] b (Sum.inl l) -
        ∑ j, Φ l j • ((1 : A) ⊗ₜ[𝕜] b (Sum.inr j))
    have hφ1 (v : V) : φ ((1 : A) ⊗ₜ[𝕜] v) = ψ v := by
      simp [φ, LinearMap.liftBaseChange_tmul]
    have hψr (j) : ψ (b (Sum.inr j)) = Pi.single j 1 := by rw [hb_inr, hψ]
    have hg (l : Fin 2) : φ (g l) = 0 := by
      simp only [g, map_sub, map_sum, map_smul, hφ1]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, hψr, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact sub_self _
    let bT : Basis (Fin 2 ⊕ Fin (Module.finrank 𝕜 V - 2)) A (A ⊗[𝕜] V) := b.baseChange A
    have hrepr_inl (l l' : Fin 2) :
        bT.repr (g l) (Sum.inl l') = if l = l' then 1 else 0 := by
      simp only [g, bT, map_sub, map_sum, map_smul]
      simp [Finsupp.single_apply, smul_eq_mul, mul_zero]
    have hrepr_inr (l) (j) : bT.repr (g l) (Sum.inr j) = -Φ l j := by
      simp only [g, bT, map_sub, map_sum, map_smul]
      simp [Finsupp.single_apply, smul_eq_mul, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
    have hφb_inl (l : Fin 2) : φ (bT (Sum.inl l)) = Φ l := by
      simp [bT, Basis.baseChange_apply, hφ1, Φ]
    have hφb_inr (j) : φ (bT (Sum.inr j)) = Pi.single j 1 := by
      simp [bT, Basis.baseChange_apply, hφ1, hψr]
    let toGraph : (Fin 2 → A) →ₗ[A] A ⊗[𝕜] V := Fintype.linearCombination A g
    have hTG (c : Fin 2 → A) : toGraph c = ∑ l : Fin 2, c l • g l :=
      Fintype.linearCombination_apply A g c
    have hto (c : Fin 2 → A) : φ (toGraph c) = 0 := by
      rw [hTG, map_sum]
      simp only [map_smul, hg, smul_zero, Finset.sum_const_zero]
    let toKer : (Fin 2 → A) →ₗ[A] LinearMap.ker φ :=
      LinearMap.codRestrict (LinearMap.ker φ) toGraph hto
    have hval (c : Fin 2 → A) : ((toKer c : LinearMap.ker φ) : A ⊗[𝕜] V) = toGraph c := rfl
    have hcoeff (c : Fin 2 → A) (l : Fin 2) :
        bT.repr (toGraph c) (Sum.inl l) = c l := by
      rw [hTG]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
        Pi.smul_apply, hrepr_inl, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hcoeff_inr (c : Fin 2 → A) (j) :
        bT.repr (toGraph c) (Sum.inr j) = -∑ l : Fin 2, c l * Φ l j := by
      rw [hTG]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
        Pi.smul_apply, hrepr_inr, smul_eq_mul]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hz_inr (z : LinearMap.ker φ) (j) :
        bT.repr z.1 (Sum.inr j) = -∑ l : Fin 2, bT.repr z.1 (Sum.inl l) * Φ l j := by
      have hz0 : φ z.1 = 0 := z.property
      have hsum : ∑ i, bT.repr z.1 i • φ (bT i) = 0 := by
        rw [← hz0]
        conv_rhs => rw [← bT.sum_repr z.1]
        rw [map_sum]
        simp only [map_smul]
      rw [Fintype.sum_sum_type] at hsum
      simp only [hφb_inl, hφb_inr] at hsum
      have hfun := congrFun hsum j
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hfun
      exact eq_neg_of_add_eq_zero_right hfun
    have hinj : Function.Injective toKer := by
      intro c₁ c₂ hceq
      ext l
      have hgraph : toGraph c₁ = toGraph c₂ := by
        rw [← hval, ← hval, hceq]
      rw [← hcoeff c₁ l, ← hcoeff c₂ l, hgraph]
    have hsurj : Function.Surjective toKer := by
      intro z
      let c : Fin 2 → A := fun l => bT.repr z.1 (Sum.inl l)
      have hc (l : Fin 2) : c l = bT.repr z.1 (Sum.inl l) := by simp [c]
      refine ⟨c, Subtype.ext ?_⟩
      rw [hval]
      apply bT.repr.injective
      ext i
      cases i with
      | inl l => rw [hcoeff, hc]
      | inr j =>
        rw [hcoeff_inr, hz_inr z j]
    exact ⟨((Finsupp.linearEquivFunOnFinite A A (ULift.{u} (Fin 2))).trans
      (LinearEquiv.funCongrLeft A A Equiv.ulift.symm)).trans
        (LinearEquiv.ofBijective toKer ⟨hinj, hsurj⟩)⟩
  · obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hindep
    have hψsum : ∑ j, c j • ψ (a j) = 0 := by
      simpa [map_sum, map_smul] using congrArg (⇑ψ) hc
    have hcoord : algebraMap 𝕜 A (c i₀) = 0 := by
      have hfun := congrFun hψsum i₀
      simp only [Finset.sum_apply, Pi.smul_apply, hψ, Pi.single_apply, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hfun
      simpa [Algebra.algebraMap_eq_smul_one] using hfun
    have h1 : (1 : A) = 0 := by
      calc
        (1 : A) = algebraMap 𝕜 A (c i₀)⁻¹ * algebraMap 𝕜 A (c i₀) := by
          rw [← map_mul, inv_mul_cancel₀ hi₀, map_one]
        _ = algebraMap 𝕜 A (c i₀)⁻¹ * 0 := by rw [hcoord]
        _ = 0 := mul_zero _
    have hA (x : A) : x = 0 := by
      rw [← one_smul A x, h1]
      exact zero_smul A x
    have hker (y : LinearMap.ker φ) : y = 0 := by
      rw [← one_smul A y, h1]
      exact zero_smul A y
    exact ⟨LinearEquiv.ofBijective (0 : (ULift.{u} (Fin 2) →₀ A) →ₗ[A] LinearMap.ker φ)
      ⟨fun x y _ => by
        have hx : x = 0 := by ext i; exact hA (x i)
        have hy : y = 0 := by ext i; exact hA (y i)
        simp [hx, hy],
      fun y => ⟨0, by simp [hker y]⟩⟩⟩

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

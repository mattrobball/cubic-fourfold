module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.arity_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_super
public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- Coordinates of an even stage input have the parity of the selected basis vector. Their products satisfy the Koszul swap law, and the natural powers with nonzero coefficient are bounded. -/
theorem bigJFixed_loop_super {Γ J I : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ)
    (even : ∀ d, Even (degΓ d)) (n : ℕ) (δ : I → ℕ)
    (t : EulerLoopStage ω degx pos (I →₀ ℂ) n)
    (ht : t ∈ Submodule.span ℂ
      {u | ∃ (d : Γ) (m : J →₀ ℕ) (l k : ℕ) (v : I →₀ ℂ),
        (∀ i ∈ v.support, Even (degΓ d + m.sum (fun j r => (r : ℤ) * degx j) + (δ i : ℤ))) ∧
        u = (HahnSeries.single (k : ℤ) (eulerStageMonomial ω degx pos n d m *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l : ℤ))) :
            LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) :
    let x := fun (k : ℕ) (i : I) =>
      ((Finsupp.basisSingleOne : Module.Basis I ℂ (I →₀ ℂ)).baseChange
        (EulerStage ω degx pos n)).repr (eulerLoopCoeff ω degx pos (I →₀ ℂ) n k t) i
    (∃ N : ℕ, ∀ k > N, ∀ i, x k i = 0) ∧
    (∀ k i r, eulerStageTwist ω degx pos degΓ r n (x k i) =
      ((-1 : ℂ) ^ (r * (δ i : ℤ))) • x k i) ∧
    (∀ k i l j, x k i * x l j =
      (if Odd (δ i : ℤ) ∧ Odd (δ j : ℤ) then (-1 : ℤ) else 1) • (x l j * x k i)) := by
  classical
  intro x
  let wt := fun m : J →₀ ℕ => m.sum (fun j k => (k : ℤ) * degx j)
  let val := fun d m a => eulerStageMonomial ω degx pos n d m * laurentToEulerStage ω degx pos n a
  let gens := fun i => {y | ∃ d m a, (Odd (wt m) ↔ Odd (δ i : ℤ)) ∧ y = val d m a}
  let V := fun i => Submodule.span ℂ (gens i)
  have data : ∃ N : ℕ, ∀ k i, x k i ∈ V i ∧ (N < k → x k i = 0) := by
    unfold x
    induction ht using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨d,m,l,b,v,hv,rfl⟩ := hu
      refine ⟨b,fun k i => ?_⟩
      by_cases h : k = b
      · subst k
        refine ⟨?_,fun h => False.elim ((lt_irrefl _) h)⟩
        rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
        change ((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          ((HahnSeries.single (b : ℤ) (val d m (LaurentPolynomial.T l))).coeff (b : ℤ) ⊗ₜ[ℂ] v) i ∈ _
        rw [HahnSeries.coeff_single_same,Module.Basis.baseChange_repr_tmul,
          Finsupp.basisSingleOne_repr,LinearEquiv.refl_apply]
        by_cases hi : v i = 0
        · rw [hi,zero_smul]; exact (V i).zero_mem
        have hh := hv i (Finsupp.mem_support_iff.mpr hi)
        rw [add_assoc, Int.even_add] at hh
        exact (V i).smul_mem _ (Submodule.subset_span
          ⟨d,m,_,Int.even_add'.mp (hh.mp (even d)),rfl⟩)
      · have ne : (k : ℤ) ≠ (b : ℤ) := by omega
        simp [eulerLoopCoeff_def,LinearMap.rTensor_tmul,ne]
    | zero => exact ⟨0,fun k i => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      refine ⟨max a b,fun k i => ?_⟩
      rw [map_add,map_add,Finsupp.add_apply]
      exact ⟨(V i).add_mem (ha k i).1 (hb k i).1,fun h => by
        rw [(ha k i).2 (by omega),(hb k i).2 (by omega),add_zero]⟩
    | smul c u _ hu =>
      obtain ⟨a,ha⟩ := hu
      refine ⟨a,fun k i => ?_⟩
      let e := (Finsupp.basisSingleOne : Module.Basis I ℂ (I →₀ ℂ)).baseChange
        (EulerStage ω degx pos n)
      have sm (z) : e.repr (c • z) = c • e.repr z :=
        map_smul (e.repr.toLinearMap.restrictScalars ℂ) c z
      rw [map_smul,sm,Finsupp.smul_apply]
      exact ⟨(V i).smul_mem _ (ha k i).1,fun h => by rw [(ha k i).2 h,smul_zero]⟩
  obtain ⟨N,hN⟩ := data
  obtain ⟨tw,sw⟩ := bigJFixed_monomial_super ω degx pos degΓ even n
  have sign (u v : ℤ) : (-1 : ℂ) ^ (u*v) = if Odd u ∧ Odd v then -1 else 1 := by
    split_ifs with h
    · exact (h.1.mul h.2).neg_one_zpow
    · exact (Int.not_odd_iff_even.mp (mt Int.odd_mul.mp h)).neg_one_zpow
  refine ⟨⟨N,fun k h i => (hN k i).2 h⟩,?_,?_⟩
  · intro k i r
    have hx := (hN k i).1
    change x k i ∈ Submodule.span ℂ (gens i) at hx
    generalize x k i = y at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨d,m,a,hm,rfl⟩ := hy
      rw [show eulerStageTwist ω degx pos degΓ r n (val d m a) =
        ((-1 : ℂ) ^ (r * wt m)) • val d m a from tw d m a r]
      simp only [sign,hm]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add,ha,hb,smul_add]
    | smul a y _ h => rw [map_smul,h,smul_comm]
  · intro k i l j
    have hx := (hN k i).1
    have hy := (hN l j).1
    change x k i ∈ Submodule.span ℂ (gens i) at hx
    change x l j ∈ Submodule.span ℂ (gens j) at hy
    generalize x k i = y at hx ⊢
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_mul,ha,hb,mul_add,smul_add]
    | smul a y _ h => rw [smul_mul_assoc,h,mul_smul_comm,smul_comm a]
    | mem y h =>
      obtain ⟨d,m,a,hm,rfl⟩ := h
      generalize x l j = z at hy ⊢
      induction hy using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => rw [mul_add,ha,hb,add_mul,smul_add]
      | smul c z _ h => rw [mul_smul_comm,h,smul_mul_assoc,smul_comm c]
      | mem z h =>
        obtain ⟨e,o,b,ho,rfl⟩ := h
        have he : val d m a * val e o b =
            ((-1 : ℂ) ^ (wt m * wt o)) • (val e o b * val d m a) := sw d m a e o b
        rw [he]
        simp only [sign,hm,ho]
        split_ifs <;> simp
end HodgeAtoms

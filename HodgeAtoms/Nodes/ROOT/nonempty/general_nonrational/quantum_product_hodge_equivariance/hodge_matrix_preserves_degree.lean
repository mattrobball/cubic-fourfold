module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_tensor_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

@[expose] public section

open CategoryTheory
open scoped Classical TensorProduct

universe u

namespace HodgeAtoms

/-- For any finite-dimensional rational vector space `H` with a finite graded `ℚ`-basis `basis`
and a rational Hodge structure `D` whose nonzero `(p, q)`-pieces each lie in a single complexified
degree summand, the matrix of every complex point of the Hodge group in the base-changed basis
`e = basis.baseChange ℂ` has nonzero entries only between basis vectors of equal degree. -/
@[blueprint "hodge_matrix_preserves_degree"]
theorem hodgeMatrix_preserves_degree
    {H : Type u} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {ι : Type*} [Fintype ι] {α : Type*}
    (basis : Module.Basis ι ℚ H)
    (deg : ι → α)
    (D : RationalHodgeStructure H)
    (hD : ∀ p q : ℤ, D.piece (p, q) ≠ ⊥ →
      ∃ d : α, D.piece (p, q) ≤ Submodule.span ℂ (basis.baseChange ℂ '' {i : ι | deg i = d})) :
    let action := hodgeGroupComplexPointActionHom H D
    let e := basis.baseChange ℂ
    ∀ g (j k : ι), e.repr (action g (e k)) j ≠ 0 → deg j = deg k := by
  classical
  intro action e g j k hjk
  let d : α := deg k
  let π : H →ₗ[ℚ] H := basis.constr ℚ (fun i => if deg i = d then basis i else 0)
  have hπ_basis (i : ι) : π (basis i) = if deg i = d then basis i else 0 :=
    basis.constr_basis ℚ _ i
  have hπ_e (i : ι) : π.baseChange ℂ (e i) = if deg i = d then e i else 0 := by
    rw [show e i = (1 : ℂ) ⊗ₜ[ℚ] basis i from basis.baseChange_apply ℂ i,
      LinearMap.baseChange_tmul, hπ_basis]
    split_ifs <;> simp
  have hπ_span (m : α) {x : ℂ ⊗[ℚ] H}
      (hx : x ∈ Submodule.span ℂ (e '' {i : ι | deg i = m})) :
      π.baseChange ℂ x = if m = d then x else 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => ?_) (fun c u _ hu => ?_) hx
    · rintro _ ⟨i, hi, rfl⟩
      rw [hπ_e, show deg i = m from hi]
    · rw [map_add, hu, hv]
      split_ifs <;> simp
    · rw [map_smul, hu]
      split_ifs <;> simp
  have hπ_weight (z : Circle) (x : ℂ ⊗[ℚ] H) :
      π.baseChange ℂ (D.complexWeightAction z x) = D.complexWeightAction z (π.baseChange ℂ x) := by
    have hx : x ∈ ⨆ pq, D.piece pq := by
      rw [D.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D.piece
      (motive := fun y =>
        π.baseChange ℂ (D.complexWeightAction z y) = D.complexWeightAction z (π.baseChange ℂ y))
      hx (fun pq y hy => ?_) (by simp) (fun y₁ y₂ hy₁ hy₂ => by simp [hy₁, hy₂])
    rw [D.complexWeightAction_apply_of_mem z hy]
    by_cases hbot : D.piece pq = ⊥
    · rw [hbot, Submodule.mem_bot] at hy
      subst hy
      simp
    · obtain ⟨m, hm⟩ := hD pq.1 pq.2 hbot
      rw [map_smul, hπ_span m (hm hy)]
      split_ifs
      · rw [D.complexWeightAction_apply_of_mem z hy]
      · simp
  let F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 1 => H) H :=
    { toFun := fun v => π (v 0)
      map_update_add' := fun v i x y => by fin_cases i; simp
      map_update_smul' := fun v i r x => by fin_cases i; simp }
  let b := Module.finBasis ℚ H
  let B := Algebra.TensorProduct.basis ℂ b
  let F_C : (Fin 1 → ℂ ⊗[ℚ] H) → ℂ ⊗[ℚ] H := fun v =>
    ∑ r, formStabilizerScalarExtension ((b.coord r).compMultilinearMap F) ℂ v •
      ((1 : ℂ) ⊗ₜ[ℚ] b r)
  have hFC_eq (x : ℂ ⊗[ℚ] H) : F_C (fun _ => x) = π.baseChange ℂ x := by
    have hcoeff (r : Fin (Module.finrank ℚ H)) :
        formStabilizerScalarExtension ((b.coord r).compMultilinearMap F) ℂ (fun _ => x) =
          ∑ s : Fin (Module.finrank ℚ H),
            B.equivFun x s * algebraMap ℚ ℂ (b.coord r (π (b s))) := by
      simp only [formStabilizerScalarExtension, sum_apply,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, smul_eq_mul,
        LinearMap.compMultilinearMap_apply, F, MultilinearMap.coe_mk, B, b]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℚ H))) _ _ ?_
      intro a
      simp
    calc
      F_C (fun _ => x)
          = ∑ r, (∑ s, B.equivFun x s * algebraMap ℚ ℂ (b.coord r (π (b s)))) •
              ((1 : ℂ) ⊗ₜ[ℚ] b r) := by
        dsimp only [F_C]
        refine Finset.sum_congr rfl fun r _ => by rw [hcoeff r]
      _ = ∑ s, B.equivFun x s •
            (∑ r, algebraMap ℚ ℂ (b.coord r (π (b s))) • ((1 : ℂ) ⊗ₜ[ℚ] b r)) := by
        simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
      _ = ∑ s, B.equivFun x s • ((1 : ℂ) ⊗ₜ[ℚ] (∑ r, b.coord r (π (b s)) • b r)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      _ = ∑ s, B.equivFun x s • π.baseChange ℂ (B s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Module.Basis.coord_apply]
        rw [b.sum_repr (π (b s)), Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul]
      _ = π.baseChange ℂ (∑ s, B.equivFun x s • B s) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
      _ = π.baseChange ℂ x := by
        rw [B.sum_equivFun x]
  have hCircle : ∀ (z : Circle) (v : Fin 1 → ℂ ⊗[ℚ] H),
      F_C (fun i =>
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (v i)) =
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
        ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
          (CircleAction.circle_action D z)).trans
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (F_C v) := by
    intro z v
    have hc (x : ℂ ⊗[ℚ] H) :
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) x =
        D.complexWeightAction z x := by
      have h := (CircleAction.circle_action_complexification D).2 z
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    have hv : v = fun _ => v 0 := funext fun i => by fin_cases i; rfl
    rw [hv]
    simp only [hc, hFC_eq]
    exact hπ_weight z (v 0)
  have heq := hodgeTensorEquivariance H D 1 F hCircle g (fun _ => e k)
  change F_C (fun _ => action g (e k)) = action g (F_C (fun _ => e k)) at heq
  rw [hFC_eq, hFC_eq] at heq
  have hfix : π.baseChange ℂ (action g (e k)) = action g (e k) := by
    have hek : π.baseChange ℂ (e k) = e k := by
      rw [hπ_e]
      simp [d]
    rw [hek] at heq
    exact heq
  have hrepr_π (v : ℂ ⊗[ℚ] H) :
      e.repr (π.baseChange ℂ v) j = if deg j = d then e.repr v j else 0 := by
    change e.coord j (π.baseChange ℂ v) = _
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, hπ_e j]
      split_ifs <;> simp
    · intro i _ hij
      rw [map_smul, hπ_e i]
      split_ifs
      · simp [Module.Basis.coord_apply, hij]
      · simp
    · simp
  have hval := congrArg (fun v => e.repr v j) hfix
  rw [hrepr_π] at hval
  by_contra hne
  simp only [d, hne, ↓reduceIte] at hval
  exact hjk hval.symm

end HodgeAtoms

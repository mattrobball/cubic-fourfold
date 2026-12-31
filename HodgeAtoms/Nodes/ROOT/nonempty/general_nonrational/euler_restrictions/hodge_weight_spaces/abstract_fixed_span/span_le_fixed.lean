module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_tensor_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

@[expose] public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The complex span of the rational diagonal vectors is contained in the fixed subspace of
the Hodge group. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed"]
theorem hodgeGroupDiagonalSpan_le_fixedSubspace
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    Submodule.span ℂ (Set.range fun x :
        {x : H // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)} => (1 : ℂ) ⊗ₜ[ℚ] (x : H)) ≤
      Offline.hodgeGroupComplexFixedSubspace H D := by
  -- Step 1: weight action fixes the diagonal sum.
  have hweight_diag : ∀ (z : Circle) (v : ℂ ⊗[ℚ] H),
      v ∈ ⨆ p : ℤ, D.piece (p, p) → D.complexWeightAction z v = v := by
    intro z v hv
    refine Submodule.iSup_induction (fun p : ℤ => D.piece (p, p)) (motive := fun y => D.complexWeightAction z y = y) hv (fun p y hy => ?_) ?_ (fun y₁ y₂ h₁ h₂ => ?_)
    · rw [D.complexWeightAction_apply_of_mem z hy]
      simp
    · simp
    · simp [h₁, h₂]
  -- Step 2: the complexified circle action is the weight action.
  have hc_eq : ∀ (z : Circle) (w : ℂ ⊗[ℚ] H),
      D.complexWeightAction z w =
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H)) w := by
    intro z w
    have h2 := (CircleAction.circle_action_complexification D).2 z
    have hw : D.complexWeightAction z w =
        TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z))
            ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm w)) := by
      have := h2 ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm w)
      rwa [LinearEquiv.apply_symm_apply] at this
    rw [hw]
    rfl
  rw [Submodule.span_le]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  -- The constant multilinear map with value `x`, viewed as a Hodge tensor with `n = 0`.
  let Fx : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 0 => H) H :=
    ⟨fun _ => x, fun m i _ _ => i.elim0, fun m i _ _ => i.elim0⟩
  have hFx : ∀ v : Fin 0 → H, Fx v = x := fun _ => rfl
  -- Its complexification is the constant `1 ⊗ x`.
  have hscalar : ∀ (k : Fin (Module.finrank ℚ H)) (v : Fin 0 → ℂ ⊗[ℚ] H),
      formStabilizerScalarExtension (((Module.finBasis ℚ H).coord k).compMultilinearMap Fx) ℂ v =
        algebraMap ℚ ℂ ((Module.finBasis ℚ H).coord k x) := by
    intro k v
    unfold formStabilizerScalarExtension
    simp only [FunLike.coe_sum, Finset.sum_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiRing_apply, MultilinearMap.compMultilinearMap_apply, hFx]
    -- The sum over `Fin 0 → Fin d` has the single empty function; the empty product is `1`.
    have hunique : ∀ (a : Fin 0 → Fin (Module.finrank ℚ H)), a = fun i => i.elim0 := fun a => by
      funext i
      exact i.elim0
    have huniv : (Finset.univ : Finset (Fin 0 → Fin (Module.finrank ℚ H))) =
        {fun i => i.elim0} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact hunique a
    rw [huniv, Finset.sum_singleton]
    simp [hFx]
  have hFC : ∀ v : Fin 0 → ℂ ⊗[ℚ] H,
      (∑ k, formStabilizerScalarExtension (((Module.finBasis ℚ H).coord k).compMultilinearMap Fx) ℂ v •
        ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ H) k)) = (1 : ℂ) ⊗ₜ[ℚ] x := by
    intro v
    have hx_eq : x = ∑ k, ((Module.finBasis ℚ H).coord k x) • (Module.finBasis ℚ H) k := ((Module.finBasis ℚ H).sum_repr x).symm
    conv_rhs => rw [hx_eq]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hscalar k v]
    have hsm : (1 : ℂ) ⊗ₜ[ℚ] (((Module.finBasis ℚ H).coord k x) • (Module.finBasis ℚ H) k) = ((Module.finBasis ℚ H).coord k x) • ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ H) k) := by
      simp [TensorProduct.tmul_smul]
    rw [hsm]
    apply IsScalarTower.algebraMap_smul
  -- Circle equivariance holds because the weight action fixes the diagonal.
  have hCircle : ∀ (z : Circle) (v : Fin 0 → ℂ ⊗[ℚ] H),
      (∑ k, formStabilizerScalarExtension (((Module.finBasis ℚ H).coord k).compMultilinearMap Fx) ℂ
        (fun i => ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (v i)) •
          ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ H) k)) =
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H)))
          (∑ k, formStabilizerScalarExtension (((Module.finBasis ℚ H).coord k).compMultilinearMap Fx) ℂ v •
            ((1 : ℂ) ⊗ₜ[ℚ] (Module.finBasis ℚ H) k)) := by
    intro z v
    rw [hFC, hFC]
    rw [← hc_eq z ((1 : ℂ) ⊗ₜ[ℚ] x)]
    exact (hweight_diag z ((1 : ℂ) ⊗ₜ[ℚ] x) hx).symm
  have hFix := hodgeTensorEquivariance H D 0 Fx hCircle
  show (1 : ℂ) ⊗ₜ[ℚ] x ∈ Offline.hodgeGroupComplexFixedSubspace H D
  rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff]
  intro g
  have hg := hFix g (fun i => i.elim0)
  dsimp only at hg
  have e1 := hFC (fun i => (hodgeGroupComplexPointActionHom H D g) i.elim0)
  have e2 := hFC (fun i => i.elim0)
  rw [e1, e2] at hg
  exact hg.symm

end HodgeAtoms

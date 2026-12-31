module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- If a ring isomorphism `Φ₀ : R₁ ≃+* R₂` and a `K`-linear equivalence `eB₀ : V₂ ≃ₗ[K] V₁`
induce an intertwining `Ψ₀ (r ⊗ₜ v) = Φ₀ r ⊗ₜ eB₀.symm v` between `R₁`-linear and `R₂`-linear
endomorphisms `T₁` and `T₂` preserving subspaces `S₁ = eB₀(S₂)`, then `Φ₀` maps the
base-change characteristic polynomial of `T₁` on `S₁` to that of `T₂` on `S₂`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.base_change_charpoly_transport"]
theorem baseChangeCharpoly_of_intertwining
    {K R₁ R₂ V₁ V₂ : Type*} [Field K] [CommRing R₁] [CommRing R₂]
    [Algebra K R₁] [Algebra K R₂]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Φ₀ : R₁ ≃+* R₂) (eB₀ : V₂ ≃ₗ[K] V₁)
    (Ψ₀ : (R₁ ⊗[K] V₁) ≃ₗ[K] (R₂ ⊗[K] V₂))
    (hΨ₀ : ∀ (r : R₁) (v : V₁), Ψ₀ (r ⊗ₜ[K] v) = Φ₀ r ⊗ₜ[K] eB₀.symm v)
    (T₁ : (R₁ ⊗[K] V₁) →ₗ[R₁] (R₁ ⊗[K] V₁))
    (T₂ : (R₂ ⊗[K] V₂) →ₗ[R₂] (R₂ ⊗[K] V₂))
    (hOp₀ : ∀ y, Ψ₀ (T₁ y) = T₂ (Ψ₀ y))
    (S₁ : Submodule K V₁) (S₂ : Submodule K V₂)
    (hS : Submodule.map eB₀.toLinearMap S₂ = S₁)
    (hinv₁ : ∀ x ∈ S₁.baseChange R₁, T₁ x ∈ S₁.baseChange R₁)
    (hinv₂ : ∀ x ∈ S₂.baseChange R₂, T₂ x ∈ S₂.baseChange R₂) :
    Polynomial.map Φ₀.toRingHom
      (baseChangeCharpoly (K := K) (R := R₁) (V := V₁) S₁ T₁ hinv₁) =
    baseChangeCharpoly (K := K) (R := R₂) (V := V₂) S₂ T₂ hinv₂ := by
  classical
  let b' : Module.Basis (Fin (Module.finrank K S₂)) K S₂ := Module.finBasis K S₂
  let eS : S₂ ≃ₗ[K] S₁ := (eB₀.submoduleMap S₂).trans (LinearEquiv.ofEq _ _ hS)
  let b : Module.Basis (Fin (Module.finrank K S₂)) K S₁ := b'.map eS
  have hb_val : ∀ j, (b j : V₁) = eB₀ (b' j : V₂) := fun _ => rfl
  let eBase := Submodule.toBaseChange.toLinearEquiv R₁ S₁
  let bR : Module.Basis (Fin (Module.finrank K S₂)) R₁ (R₁ ⊗[K] S₁) :=
    Module.Basis.baseChange R₁ b
  have hbR_val : ∀ l, ((eBase (bR l) : S₁.baseChange R₁) : R₁ ⊗[K] V₁) =
      (1 : R₁) ⊗ₜ[K] (b l : V₁) := by
    intro l
    simp [bR, eBase]
  let N : Matrix (Fin (Module.finrank K S₂)) (Fin (Module.finrank K S₂)) R₁ := fun l j =>
    bR.repr (eBase.symm ⟨T₁ ((1 : R₁) ⊗ₜ[K] (b j : V₁)),
      hinv₁ _ (Submodule.tmul_mem_baseChange_of_mem (1 : R₁) (b j).2)⟩) l
  have hMat₁ : ∀ j, T₁ ((1 : R₁) ⊗ₜ[K] (b j : V₁)) = ∑ l, N l j ⊗ₜ[K] (b l : V₁) := by
    intro j
    let y0 : S₁.baseChange R₁ :=
      ⟨T₁ ((1 : R₁) ⊗ₜ[K] (b j : V₁)),
        hinv₁ _ (Submodule.tmul_mem_baseChange_of_mem (1 : R₁) (b j).2)⟩
    have hrepr := bR.sum_repr (eBase.symm y0)
    have happ := congrArg (fun z => ((eBase z : S₁.baseChange R₁) : R₁ ⊗[K] V₁)) hrepr.symm
    rw [eBase.apply_symm_apply] at happ
    refine happ.trans ?_
    rw [map_sum eBase, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eBase.map_smul, Submodule.coe_smul_of_tower, hbR_val l,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hMat₂ : ∀ j, T₂ ((1 : R₂) ⊗ₜ[K] (b' j : V₂)) =
      ∑ l, (N.map Φ₀.toRingHom) l j ⊗ₜ[K] (b' l : V₂) := by
    intro j
    have hstep := congrArg Ψ₀ (hMat₁ j)
    rw [hOp₀, hΨ₀, Φ₀.map_one, hb_val j, eB₀.symm_apply_apply] at hstep
    refine hstep.trans ?_
    rw [map_sum Ψ₀]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hΨ₀, hb_val l, eB₀.symm_apply_apply]
    rfl
  rw [baseChangeCharpoly_eq_matrix_charpoly S₁ T₁ hinv₁ b N hMat₁,
    baseChangeCharpoly_eq_matrix_charpoly S₂ T₂ hinv₂ b' (N.map Φ₀.toRingHom) hMat₂,
    Matrix.charpoly_map]

end HodgeAtoms

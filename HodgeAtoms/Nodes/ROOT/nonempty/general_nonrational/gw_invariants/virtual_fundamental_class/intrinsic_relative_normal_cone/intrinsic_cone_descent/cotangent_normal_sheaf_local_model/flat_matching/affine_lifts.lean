module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.differential_chart.lift
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.differential_chart.affine_pullback

public section
open CategoryTheory AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport the generation and linear lifting properties of an affine pullback
through identifications of the two section spaces and target scalars. -/
theorem affine_pullback_section_lifts {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    {A : Type*} [CommRing A] (σ : Γ(Y, ⊤) ≃+* A)
    {I P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (i : Γ(M, ⊤) ≃ I) (j : Γ((Scheme.Modules.pullback g).obj M, ⊤) ≃+ P)
    (hj : ∀ (a : Γ(Y, ⊤)) z, j (a • z) = σ a • j z)
    (e : I → P) (y : I → Q)
    (he : ∀ m, e (i m) = j (g.pullbackSections M ⊤ m))
    (ha : ∀ m n, y (i (m + n)) = y (i m) + y (i n))
    (hs : ∀ (a : Γ(X, ⊤)) m, y (i (a • m)) = σ (g.appTop a) • y (i m)) :
    Submodule.span A (Set.range e) = ⊤ ∧ ∃ l : P →ₗ[A] Q, ∀ t, l (e t) = y t := by
  constructor
  · apply top_unique
    intro p hp
    clear hp
    obtain ⟨z, rfl⟩ := j.surjective p
    have h := affine_pullback_span_of_span g M (fun m => m) (by simp)
    have hz : z ∈ Submodule.span Γ(Y, ⊤) (Set.range fun m =>
        (show Γ((Scheme.Modules.pullback g).obj M, ⊤) from g.pullbackSections M ⊤ m)) := by
      rw [h]
      exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact Submodule.subset_span ⟨i m, he m⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
    | smul a x _ hx => rw [hj]; exact Submodule.smul_mem _ _ hx
  · obtain ⟨l, hl, hm, hv⟩ := affine_pullback_lift g M σ.toRingHom (fun m => y (i m)) ha hs
    refine ⟨{ toFun := fun p => l (j.symm p)
              map_add' := by intros; rw [map_add, hl]
              map_smul' := ?_ }, ?_⟩
    · intro a p
      obtain ⟨b, rfl⟩ := σ.surjective a
      obtain ⟨z, rfl⟩ := j.surjective p
      rw [← hj, j.symm_apply_apply, j.symm_apply_apply]
      exact hm b z
    · intro t
      obtain ⟨m, rfl⟩ := i.surjective t
      change l (j.symm (e (i m))) = _
      rw [he, j.symm_apply_apply, hv]

end HodgeAtoms.Stack

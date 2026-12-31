module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.wedgeAlgebra

/-!
# Smooth complex differential forms on a complex manifold

Let Y be a complex manifold and let k be a natural number. This node specializes `complex_valued_forms` to the complex manifold setting. Specifically, A^k(Y) is defined as the set of smooth complex-valued differential k-forms on the underlying real manifold of Y. This node reuses the construction of `complex_valued_forms` and `wedge_algebra` on the underlying real tangent bundle of Y. The family A^k(Y), for natural numbers k, forms a complex vector space with a graded-commutative, associative wedge product, with the constant function 1 as a two-sided unit.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v

/-- The complex vector spaces `A^k(Y)` of smooth complex differential `k`-forms on a complex
manifold `Y`.

This node specializes `complex_valued_forms` to the complex manifold setting. Specifically, A^k(Y) is defined as the set of smooth complex-valued differential k-forms on the underlying real manifold of Y. This node reuses the construction of `complex_valued_forms` and `wedge_algebra` on the underlying real tangent bundle of Y. The family A^k(Y), for natural numbers k, forms a complex vector space with a graded-commutative, associative wedge product, with the constant function 1 as a two-sided unit. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_k_forms"]
noncomputable def HodgeAtoms.smoothKForms
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] :
    { A : ∀ k : ℕ, Submodule ℂ (∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) //
      (∀ (k : ℕ) (η : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ),
        η ∈ A k ↔
          ∀ e ∈ (HodgeAtoms.complexFormBundle (Module.finrank ℂ E) rfl Y k).1.pretrivializationAtlas,
            ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ) ∞
              (fun y => (e (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (η y))).2) e.baseSet) ∧
      (∀ η : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ,
        η ∈ A 0 ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => η y (fun i => Fin.elim0 i))) ∧
      (∃ (S : Submodule ℂ (Y → ℂ)) (φ : A 0 ≃ₗ[ℂ] S),
        (∀ f : Y → ℂ, f ∈ S ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) ∧
        ∀ (η : A 0) (y : Y), (φ η : Y → ℂ) y =
          (η : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ) y (fun i => Fin.elim0 i)) ∧
      (∃ _ : IsManifold 𝓘(ℝ, E) ∞ Y, A = (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1) ∧
      ∃ w : ∀ k l : ℕ, A k →ₗ[ℂ] A l →ₗ[ℂ] A (k + l),
        (∀ (k l : ℕ) (α : A k) (β : A l) (y : Y),
          ((w k l α β : A (k + l)) : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (k + l)]→L[ℝ] ℂ) y =
            (HodgeAtoms.fibreWedge E).1
              ((α : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) y)
              ((β : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin l]→L[ℝ] ℂ) y)) ∧
        (∀ (k l m : ℕ) (α : A k) (β : A l) (γ : A m) (y : Y)
            (v : Fin (k + l + m) → TangentSpace 𝓘(ℝ, E) y),
          ((w (k + l) m (w k l α β) γ : A (k + l + m)) :
              ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (k + l + m)]→L[ℝ] ℂ) y v =
            ((w k (l + m) α (w l m β γ) : A (k + (l + m))) :
              ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (k + (l + m))]→L[ℝ] ℂ) y
              (fun i => v (Fin.cast (Nat.add_assoc k l m).symm i))) ∧
        (∃ one : A 0,
          (∀ y : Y, ((one : A 0) : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ) y =
            ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (1 : ℂ)) ∧
          (∀ (l : ℕ) (β : A l) (y : Y) (v : Fin (0 + l) → TangentSpace 𝓘(ℝ, E) y),
            ((w 0 l one β : A (0 + l)) :
                ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (0 + l)]→L[ℝ] ℂ) y v =
              ((β : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin l]→L[ℝ] ℂ) y)
                (fun i => v (Fin.cast (Nat.zero_add l).symm i))) ∧
          (∀ (k : ℕ) (α : A k) (y : Y) (v : Fin (k + 0) → TangentSpace 𝓘(ℝ, E) y),
            ((w k 0 α one : A (k + 0)) :
                ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (k + 0)]→L[ℝ] ℂ) y v =
              ((α : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) y)
                (fun i => v (Fin.cast (Nat.add_zero k).symm i)))) ∧
        (∀ (k l : ℕ) (α : A k) (β : A l) (y : Y) (v : Fin (l + k) → TangentSpace 𝓘(ℝ, E) y),
          ((w l k β α : A (l + k)) :
              ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (l + k)]→L[ℝ] ℂ) y v =
            ((-1 : ℂ) ^ (k * l)) *
              ((w k l α β : A (k + l)) :
                ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (k + l)]→L[ℝ] ℂ) y
                (fun i => v (Fin.cast (Nat.add_comm k l) i))) } := by
  -- the holomorphic atlas of `Y`, read as a smooth real atlas
  have hreal : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  let forms := HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y
  let wedge := HodgeAtoms.wedgeAlgebra 𝓘(ℝ, E) Y
  refine ⟨forms.1, fun k η => ?_, forms.2.2.1, forms.2.2.2, ⟨hreal, rfl⟩, wedge.1, wedge.2⟩
  rw [forms.2.1 k η]
  -- the trivialisations of `L` are those induced by the charts of the tangent bundle
  constructor
  · rintro h _ ⟨e₁, e₂, he₁, he₂, rfl⟩
    obtain rfl := Bundle.Trivial.eq_trivialization Y ℂ e₂
    refine ((h e₁).mono Set.inter_subset_left).congr fun y _ => ?_
    ext v
    simp [Pretrivialization.continuousAlternatingMap_apply]
  · intro h e₁ he₁
    have he : Pretrivialization.continuousAlternatingMap ℝ (Fin k) e₁
        (Bundle.Trivial.trivialization Y ℂ) ∈
        (HodgeAtoms.complexFormBundle (Module.finrank ℂ E) rfl Y k).1.pretrivializationAtlas :=
      ⟨e₁, Bundle.Trivial.trivialization Y ℂ, he₁, ⟨Set.mem_singleton _⟩, rfl⟩
    refine ((h _ he).mono (Set.subset_inter subset_rfl (Set.subset_univ _))).congr fun y _ => ?_
    ext v
    simp [Pretrivialization.continuousAlternatingMap_apply]

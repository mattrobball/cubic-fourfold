module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.bundle_summand
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum

/-! # Retracts of finite direct sums of bundles on a stack -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- A finite sum of endomorphisms factoring through bundles factors through their direct sum. -/
theorem exists_foldr_biprod_factor (B z : StackFiniteLocallyFreeModule Z) {ι : Type*} (l : List ι)
    (K : ι → StackFiniteLocallyFreeModule Z) (u : ∀ i, B.carrier ⟶ (K i).carrier)
    (v : ∀ i, (K i).carrier ⟶ B.carrier) :
    ∃ (U : B.carrier ⟶ ((l.map K).foldr stackFiniteLocallyFree_biprod z).carrier)
      (V : ((l.map K).foldr stackFiniteLocallyFree_biprod z).carrier ⟶ B.carrier),
      U ≫ V = (l.map fun i => u i ≫ v i).sum := by
  induction l with
  | nil => exact ⟨0, 0, zero_comp⟩
  | cons a l ih =>
    obtain ⟨U, V, h⟩ := ih
    let N := (l.map K).foldr stackFiniteLocallyFree_biprod z
    obtain ⟨ψ, h₁, h₂⟩ := stackFiniteLocallyFree_biprod_exists_lift (K a) N (u a) U
    let φ : (stackFiniteLocallyFree_biprod (K a) N).carrier ⟶ B.carrier :=
      stackFiniteLocallyFree_biprod_fst (K a) N ≫ v a +
        stackFiniteLocallyFree_biprod_snd (K a) N ≫ V
    refine ⟨ψ, φ, ?_⟩
    have hRHS : (List.map (fun i => u i ≫ v i) (a :: l)).sum = u a ≫ v a + U ≫ V := by
      rw [List.map_cons, List.sum_cons, ← h]
    calc ψ ≫ φ = ψ ≫ (stackFiniteLocallyFree_biprod_fst (K a) N ≫ v a +
            stackFiniteLocallyFree_biprod_snd (K a) N ≫ V) := rfl
      _ = ψ ≫ (stackFiniteLocallyFree_biprod_fst (K a) N ≫ v a) +
            ψ ≫ (stackFiniteLocallyFree_biprod_snd (K a) N ≫ V) :=
          Preadditive.comp_add _ _ _ _ _ _
      _ = (ψ ≫ stackFiniteLocallyFree_biprod_fst (K a) N) ≫ v a +
            (ψ ≫ stackFiniteLocallyFree_biprod_snd (K a) N) ≫ V := by
          rw [← Category.assoc, ← Category.assoc]
      _ = u a ≫ v a + U ≫ V := by rw [h₁, h₂]
      _ = (List.map (fun i => u i ≫ v i) (a :: l)).sum := hRHS.symm

/-- A retract of a bundle is a direct summand. -/
theorem exists_biprod_iso_of_retract (B S : StackFiniteLocallyFreeModule Z)
    (U : B.carrier ⟶ S.carrier) (V : S.carrier ⟶ B.carrier) (h : U ≫ V = 𝟙 _) :
    ∃ C : StackFiniteLocallyFreeModule Z,
      Nonempty ((stackFiniteLocallyFree_biprod B C).carrier ≅ S.carrier) := by
  have he : (𝟙 S.carrier - V ≫ U) ≫ (𝟙 S.carrier - V ≫ U) = 𝟙 S.carrier - V ≫ U := by
    have : (V ≫ U) ≫ V ≫ U = V ≫ U := by
      rw [Category.assoc, ← Category.assoc U, h, Category.id_comp]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, this]
    simp only [Category.id_comp, Category.comp_id, sub_self, sub_zero]
  obtain ⟨C, i, q, h₁, h₂⟩ := exists_bundle_of_idempotent S _ he
  obtain ⟨e⟩ := stackFiniteLocallyFree_iso_biprod_of_split i q U V h₁ h
    (by rw [h₂, sub_add_cancel])
  exact ⟨C, ⟨e.symm⟩⟩

end HodgeAtoms.Stack

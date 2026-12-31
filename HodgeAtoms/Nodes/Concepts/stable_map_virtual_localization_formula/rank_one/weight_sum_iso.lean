module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.bundle_summand
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum

/-! # Orthogonal decompositions into finite direct sums of bundles on a stack -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- Pairwise orthogonal split summands whose projectors sum to the identity present the
bundle as the iterated binary direct sum in any ordering without repetitions. -/
theorem exists_foldr_biprod_iso (B z : StackFiniteLocallyFreeModule Z) (hz : IsZero z.carrier)
    {ι : Type*} (l : List ι) (hl : l.Nodup) (K : ι → StackFiniteLocallyFreeModule Z)
    (u : ∀ i, B.carrier ⟶ (K i).carrier) (v : ∀ i, (K i).carrier ⟶ B.carrier)
    (hd : ∀ i, v i ≫ u i = 𝟙 _) (ho : ∀ i j, i ≠ j → v i ≫ u j = 0)
    (hs : (l.map fun i => u i ≫ v i).sum = 𝟙 _) :
    Nonempty (B.carrier ≅ ((l.map K).foldr stackFiniteLocallyFree_biprod z).carrier) := by
  suffices aux : ∀ L : List ι, L.Nodup →
      ∃ (U : B.carrier ⟶ ((L.map K).foldr stackFiniteLocallyFree_biprod z).carrier)
        (V : ((L.map K).foldr stackFiniteLocallyFree_biprod z).carrier ⟶ B.carrier),
        U ≫ V = (L.map fun i => u i ≫ v i).sum ∧ V ≫ U = 𝟙 _ ∧
        ∀ i, i ∉ L → v i ≫ U = 0 ∧ V ≫ u i = 0 by
    obtain ⟨U, V, h, k, -⟩ := aux l hl
    exact ⟨⟨U, V, h.trans hs, k⟩⟩
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨0, 0, zero_comp, hz.eq_of_src _ _, fun _ _ => ⟨comp_zero, zero_comp⟩⟩
  | cons a L ih =>
    intro hL
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨U, V, h, k, hdisj⟩ := ih hL
    obtain ⟨haU, hVa⟩ := hdisj a ha
    let N := (L.map K).foldr stackFiniteLocallyFree_biprod z
    let p := stackFiniteLocallyFree_biprod_fst (K a) N
    let q := stackFiniteLocallyFree_biprod_snd (K a) N
    obtain ⟨ψ, hp, hq⟩ := stackFiniteLocallyFree_biprod_exists_lift (K a) N (u a) U
    change ψ ≫ p = _ at hp
    change ψ ≫ q = _ at hq
    refine ⟨ψ, p ≫ v a + q ≫ V, ?_, ?_, ?_⟩
    · erw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hp, hq, h]
      rfl
    · apply stackFiniteLocallyFree_biprod_hom_ext (K a) N
      · change _ ≫ p = _ ≫ p
        erw [Category.assoc, hp, Preadditive.add_comp, Category.assoc, Category.assoc,
          hd, hVa, comp_zero, add_zero, Category.comp_id]
      · change _ ≫ q = _ ≫ q
        erw [Category.assoc, hq, Preadditive.add_comp, Category.assoc, Category.assoc,
          haU, k, comp_zero, zero_add, Category.comp_id]
    · intro i hi
      obtain ⟨hia, hiL⟩ := not_or.mp (mt List.mem_cons.mpr hi)
      obtain ⟨hiU, hVi⟩ := hdisj i hiL
      constructor
      · apply stackFiniteLocallyFree_biprod_hom_ext (K a) N
        · change _ ≫ p = _ ≫ p
          erw [Category.assoc, hp, ho i a hia, zero_comp]
        · change _ ≫ q = _ ≫ q
          erw [Category.assoc, hq, hiU, zero_comp]
      · erw [Preadditive.add_comp, Category.assoc, Category.assoc, ho a i (Ne.symm hia),
          hVi, comp_zero, add_zero]

end HodgeAtoms.Stack

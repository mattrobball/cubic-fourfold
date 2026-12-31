module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Extend the étale morphism by zero to constant-rank summands, lift it,
and compose with the original inclusion and projection. -/
theorem stackFiniteLocallyFree_toEtaleMap_surjective
    {S : Scheme.{u}} [CompactSpace S] (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M N : StackFiniteLocallyFreeModule Y.X) :
    Function.Surjective (stackFiniteLocallyFree_toEtaleMap (M₀ := M) (M₁ := N)) := by
  intro φ
  have split (F : StackFiniteLocallyFreeModule Y.X) (n : ℕ) :
      ∃ (i : F.carrier ⟶ (stackPadding F n).carrier)
        (p : (stackPadding F n).carrier ⟶ F.carrier), i ≫ p = 𝟙 _ := by
    induction n with
    | zero =>
      rw [stackPadding_zero]
      exact ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
    | succ n ih =>
      obtain ⟨i, p, hi⟩ := ih
      obtain ⟨_, q, _, s, _, hs, _, _⟩ := stackPadding_succ_splitting F n
      exact ⟨i ≫ s, q ≫ p, by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, hi]⟩
  obtain ⟨m, hm⟩ := stackFiniteLocallyFree_rank_bounded_of_finiteType Y hft M
  obtain ⟨n, hn⟩ := stackFiniteLocallyFree_rank_bounded_of_finiteType Y hft N
  obtain ⟨i, p, hi⟩ := split M m
  obtain ⟨j, q, hj⟩ := split N n
  let ψ := stackFiniteLocallyFree_toEtaleMap p ≫ φ ≫ stackFiniteLocallyFree_toEtaleMap j
  let f := etaleMap_carrierMap Y hY (stackPadding M m) (stackPadding N n)
    (stackPadding_rank_of_bound M m hm) (stackPadding_rank_of_bound N n hn) ψ
  have hf : stackFiniteLocallyFree_toEtaleMap f = ψ :=
    etaleMap_carrierMap_toEtaleMap Y hY _ _
      (stackPadding_rank_of_bound M m hm) (stackPadding_rank_of_bound N n hn) ψ
  refine ⟨i ≫ f ≫ q, ?_⟩
  rw [stackFiniteLocallyFree_toEtaleMap_comp, stackFiniteLocallyFree_toEtaleMap_comp, hf]
  dsimp only [ψ]
  rw [Category.assoc, Category.assoc, ← stackFiniteLocallyFree_toEtaleMap_comp, hj,
    stackFiniteLocallyFree_toEtaleMap_id, Category.comp_id, ← Category.assoc,
    ← stackFiniteLocallyFree_toEtaleMap_comp, hi, stackFiniteLocallyFree_toEtaleMap_id,
    Category.id_comp]

end HodgeAtoms.Stack

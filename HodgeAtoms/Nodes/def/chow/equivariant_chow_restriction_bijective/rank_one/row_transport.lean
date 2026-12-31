module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport of Chow classes along an equality of degrees is injective. -/
theorem rationalChowReindex_injective {X : StackInGroupoids.{u}} {m n : ℤ} (h : m = n) :
    Function.Injective (rationalChowReindex (X := X) h) := by
  subst h
  intro x y hxy
  rwa [rationalChowReindex_rfl, rationalChowReindex_rfl] at hxy

/-- Flat pullback along an equivalence is bijective. -/
theorem rationalChowFlatPullback_bijective_of_isFiberwiseEquiv {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv) (hf : IsFlatMorphismDMStacks e.left)
    (hd : IsPureRelativeDimensionDMStacks e.left 0) (k : ℤ) :
    Function.Bijective (rationalChowFlatPullback hX hY e hf 0 hd k) := by
  have hp := (equiv_isProper_flat_pureDimensionZero hX hY e he).1
  have hb := chowProperPushforward_bijective_of_fiberwiseEquiv hX hY e he k
  have key := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hX hY e
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he) hp hf hd k
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hb.2 x
    obtain ⟨b, rfl⟩ := hb.2 y
    rw [← key a, ← key b, hxy]
  · intro y
    refine ⟨chowProperPushforward K k hX hY e hp
      (rationalChowReindex (X := X.X) (Int.add_zero k) y), ?_⟩
    exact rationalChowReindex_injective (Int.add_zero k) (key _)

/-- If flat pullback along `π` is onto with kernel the image of the first Chern class of a line
bundle, the same holds after composing `π` with an equivalence of the base. -/
theorem flatPullback_row_of_equiv {K : Type u} [Field K]
    {U M Y : StackOver (Spec (CommRingCat.of K))} (hU : IsSeparatedDMFiniteType U)
    (hM : IsSeparatedDMFiniteType M) (hY : IsSeparatedDMFiniteType Y)
    (π : StackOver.Hom U M) (hπ : IsFlatMorphismDMStacks π.left)
    (dπ : IsPureRelativeDimensionDMStacks π.left 1)
    (e : StackOver.Hom M Y) (he : e.left.IsFiberwiseEquiv)
    (E : StackFiniteLocallyFreeModule M.X) (N : StackFiniteLocallyFreeModule Y.X)
    [hE : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E)]
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale N)]
    (iso : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback e.left N) ≅
      stackFiniteLocallyFree_toEtale E))
    (h : ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hU hM π hπ 1 dπ (n - 1)) ∧
      ∀ x : rationalChowGroup M.X (n - 1),
        rationalChowFlatPullback hU hM π hπ 1 dπ (n - 1) x = 0 ↔
          ∃ y : rationalChowGroup M.X n,
            firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale E) n y = x) :
    let π' : StackOver.Hom U Y :=
      Over.homMk (π.left ≫ e.left) (by rw [Category.assoc, Over.w e, Over.w π])
    ∃ (hf : IsFlatMorphismDMStacks π'.left) (hd : IsPureRelativeDimensionDMStacks π'.left 1),
      ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hU hY π' hf 1 hd (n - 1)) ∧
        ∀ x : rationalChowGroup Y.X (n - 1),
          rationalChowFlatPullback hU hY π' hf 1 hd (n - 1) x = 0 ↔
            ∃ y : rationalChowGroup Y.X n,
              firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale N) n y = x := by
  intro π'
  obtain ⟨-, hef, hed⟩ := equiv_isProper_flat_pureDimensionZero hM hY e he
  have comp := rationalChowFlatPullback_comp hU hM hY π e hπ hef 1 0 dπ hed
  obtain ⟨hf, hd, -⟩ := comp 0
  have H : ∀ (k : ℤ) (z : rationalChowGroup Y.X k),
      rationalChowReindex (X := U.X)
          (show k + ((1 : ℕ) : ℤ) = (k + ((0 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ) by omega)
          (rationalChowFlatPullback hU hY π' hf 1 hd k z) =
        rationalChowFlatPullback hU hM π hπ 1 dπ (k + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hM hY e hef 0 hed k z) := fun k z => by
    obtain ⟨_, _, h⟩ := comp k
    exact h z
  have h' : ∀ (n m : ℤ) (hm : n - 1 = m),
      Function.Surjective (rationalChowFlatPullback hU hM π hπ 1 dπ m) ∧
      ∀ x : rationalChowGroup M.X m, rationalChowFlatPullback hU hM π hπ 1 dπ m x = 0 ↔
        ∃ y : rationalChowGroup M.X n, rationalChowReindex (X := M.X) hm
          (firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale E) n y) = x := by
    rintro n _ rfl
    simpa only [rationalChowReindex_rfl] using h n
  refine ⟨hf, hd, fun n => ?_⟩
  have bij := fun k => rationalChowFlatPullback_bijective_of_isFiberwiseEquiv hM hY e he hef hed k
  obtain ⟨hs, hk⟩ := h' (n + ((0 : ℕ) : ℤ)) (n - 1 + ((0 : ℕ) : ℤ)) (by omega)
  constructor
  · intro w
    obtain ⟨x, hx⟩ := hs (rationalChowReindex (X := U.X) (by omega) w)
    obtain ⟨z, rfl⟩ := (bij (n - 1)).2 x
    exact ⟨z, rationalChowReindex_injective _ ((H (n - 1) z).trans hx)⟩
  · intro x
    have h1 : rationalChowFlatPullback hU hY π' hf 1 hd (n - 1) x = 0 ↔
        rationalChowFlatPullback hU hM π hπ 1 dπ (n - 1 + ((0 : ℕ) : ℤ))
          (rationalChowFlatPullback hM hY e hef 0 hed (n - 1) x) = 0 := by
      rw [← H (n - 1) x]
      exact (map_eq_zero_iff _ (rationalChowReindex_injective _)).symm
    have nat : ∀ y : rationalChowGroup Y.X n,
        rationalChowReindex (X := M.X) (show n + ((0 : ℕ) : ℤ) - 1 = n - 1 + ((0 : ℕ) : ℤ) by omega)
            (firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale E) (n + ((0 : ℕ) : ℤ))
              (rationalChowFlatPullback hM hY e hef 0 hed n y)) =
          rationalChowFlatPullback hM hY e hef 0 hed (n - 1)
            (firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale N) n y) := fun y =>
      (firstChernChowOperation_flatPullback_reindex hM hY e hef 0 hed N E iso _ rfl y).trans
        (rationalChowReindex_rfl _)
    rw [h1, hk]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := (bij n).2 y
      exact ⟨y, (bij (n - 1)).1 ((nat y).symm.trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, nat y⟩

end HodgeAtoms.Stack

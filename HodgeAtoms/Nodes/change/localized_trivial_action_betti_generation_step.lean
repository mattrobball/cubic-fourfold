module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- Projection formula for the first Chern operation on rational Chow groups:
`c₁(L) ∩ p_* z = p_* (c₁(p^* L) ∩ z)` for a proper morphism `p`. -/
@[blueprint "HodgeAtoms.Stack.firstChernChowOperation_chowProperPushforward"]
theorem firstChernChowOperation_chowProperPushforward
    {X Y : StackOver (Spec (CommRingCat.of K))} (hX : DM X) (hY : DM Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (z : rationalChowGroup X.X m) :
    firstChernChowOperation Y hY L m (chowProperPushforward K m hX hY p hp z) =
      chowProperPushforward K (m - 1) hX hY p hp
        (@firstChernChowOperation K _ X hX
          (rationalSectionPullbackTarget p.left hX.1 hY.1 L)
          (isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L hL) m z) := by
  obtain ⟨w, rfl⟩ := (rationalChowQuotientComparison X hX m).exists.choose.surjective z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hpush : chowProperPushforward K m hX hY p hp
      ((rationalChowQuotientComparison X hX m).exists.choose (Submodule.Quotient.mk a)) =
      (rationalChowQuotientComparison Y hY m).exists.choose
        (Submodule.Quotient.mk (cyclePushforward hX hY p hp m a)) := by
    rw [chowProperPushforward_def]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      Submodule.mapQ_apply]
  have hcompat := firstChernOperationDMStacks_cyclePushforward hX hY p hp L m a
  refine (congrArg (firstChernChowOperation Y hY L m) hpush).trans
    ((firstChernChowOperation_mk Y hY L m _).trans (hcompat.trans (congrArg _ ?_)))
  exact (@firstChernChowOperation_mk K _ X hX _
    (isInvertible_rationalSectionPullbackTarget _ hX.1 hY.1 L hL) m a).symm

/-- A class on `X` that vanishes on the open complement of a closed substack is pushed forward
from the closed substack. -/
@[blueprint "HodgeAtoms.Stack.exists_chowProperPushforward_of_openComplement_eq_zero"]
theorem exists_chowProperPushforward_of_openComplement_eq_zero
    (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X) (hX : DM X)
    (hZ : DM (Z₀.toStackOver X)) (hU : DM (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (x : rationalChowGroup X.X k)
    (hx : rationalChowFlatPullback hU hX (Z₀.openComplement X).2 hj 0 hjdim k x = 0) :
    ∃ z, chowProperPushforward K k hZ hX (Z₀.inclusionOver X) hi z = x := by
  obtain ⟨_, _, _, _, _, _, allDegrees⟩ := chowLocalizationSequence X Z₀ hX
  obtain ⟨_, _, _, hexact, _⟩ := allDegrees k
  have castZero (m n : ℤ) (h : m = n)
      (f : rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup (Z₀.openComplement X).1.X m)
      (y : rationalChowGroup X.X k) (hy : f y = 0) :
      (cast (congrArg (fun d =>
        rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup (Z₀.openComplement X).1.X d) h) f) y
        = 0 := by
    cases h
    exact hy
  obtain ⟨z, hz⟩ := (hexact x).mp (castZero _ _ (Int.add_zero k) _ x hx)
  refine ⟨z, ?_⟩
  rw [chowProperPushforward_def]
  exact hz

/-- The induction step for generating the rational Chow groups of `P` by powers of `c₁(L)` and
classes pulled back from `Y`. Let `Z ⊆ P` be a closed substack and suppose that
`c₁(L) ∩ pr^* a = i_* prZ^* a`, that every class on `P` agrees on the complement of `Z` with a
pullback from `Y`, and that the generation statement holds on `Z`. Then it holds on `P`: a family
of subspaces of the Chow groups of `P` containing the pullbacks and stable under `c₁(L)` is
everything. -/
@[blueprint "HodgeAtoms.Stack.rationalChow_eq_top_of_closedSubstack"]
theorem rationalChow_eq_top_of_closedSubstack
    (P Y : StackOver (Spec (CommRingCat.of K))) (hP : DM P) (hY : DM Y)
    (Z₀ : ClosedSubstack P.X) (hZ : DM (Z₀.toStackOver P)) (hU : DM (Z₀.openComplement P).1)
    (hi : IsProperMorphismDMStacks hZ hP (Z₀.inclusionOver P))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement P).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement P).2.left 0)
    (m : ℕ) (pr : StackOver.Hom P Y) (hpr : IsFlatMorphismDMStacks pr.left)
    (hprdim : IsPureRelativeDimensionDMStacks pr.left (m + 1))
    (prZ : StackOver.Hom (Z₀.toStackOver P) Y) (hprZ : IsFlatMorphismDMStacks prZ.left)
    (hprZdim : IsPureRelativeDimensionDMStacks prZ.left m)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    (hclaim : ∀ (e : ℤ) (a : rationalChowGroup Y.X e),
      firstChernChowOperation P hP L (e + ((m + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a) =
        rationalChowReindex (X := P.X) (show e + (m : ℤ) = e + ((m + 1 : ℕ) : ℤ) - 1 by omega)
          (chowProperPushforward K (e + (m : ℤ)) hZ hP (Z₀.inclusionOver P) hi
            (rationalChowFlatPullback hZ hY prZ hprZ m hprZdim e a)))
    (hopen : ∀ (e : ℤ) (x : rationalChowGroup P.X (e + ((m + 1 : ℕ) : ℤ))),
      ∃ a : rationalChowGroup Y.X e,
        rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hj 0 hjdim _ x =
          rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hj 0 hjdim _
            (rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a))
    (hZgen : ∀ T : ∀ d : ℤ, Submodule ℚ (rationalChowGroup (Z₀.toStackOver P).X d),
      (∀ (e : ℤ) (a : rationalChowGroup Y.X e),
        rationalChowFlatPullback hZ hY prZ hprZ m hprZdim e a ∈ T (e + (m : ℤ))) →
      (∀ (d : ℤ) (z : rationalChowGroup (Z₀.toStackOver P).X d), z ∈ T d →
        @firstChernChowOperation K _ (Z₀.toStackOver P) hZ
          (rationalSectionPullbackTarget (Z₀.inclusionOver P).left hZ.1 hP.1 L)
          (isInvertible_rationalSectionPullbackTarget (Z₀.inclusionOver P).left hZ.1 hP.1 L hL)
          d z ∈ T (d - 1)) →
      ∀ d, T d = ⊤)
    (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup P.X d))
    (hSpr : ∀ (e : ℤ) (a : rationalChowGroup Y.X e),
      rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a ∈ S (e + ((m + 1 : ℕ) : ℤ)))
    (hSc : ∀ (d : ℤ) (x : rationalChowGroup P.X d), x ∈ S d →
      firstChernChowOperation P hP L d x ∈ S (d - 1)) :
    ∀ d, S d = ⊤ := by
  have hS_reindex (a b : ℤ) (h : a = b) (y : rationalChowGroup P.X a)
      (hy : rationalChowReindex (X := P.X) h y ∈ S b) : y ∈ S a := by
    subst h
    rwa [rationalChowReindex_rfl] at hy
  have hT := hZgen (fun d => (S d).comap
      (chowProperPushforward K d hZ hP (Z₀.inclusionOver P) hi))
    (fun e a => by
      have h := hSc _ _ (hSpr e a)
      rw [hclaim e a] at h
      exact Submodule.mem_comap.mpr (hS_reindex _ _ _ _ h))
    (fun d z hz => by
      have h := hSc d _ (Submodule.mem_comap.mp hz)
      rw [firstChernChowOperation_chowProperPushforward hZ hP (Z₀.inclusionOver P) hi L d z] at h
      exact Submodule.mem_comap.mpr h)
  intro d
  obtain ⟨e, rfl⟩ : ∃ e : ℤ, d = e + ((m + 1 : ℕ) : ℤ) := ⟨d - ((m + 1 : ℕ) : ℤ), by omega⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, ha⟩ := hopen e x
  obtain ⟨z, hz⟩ := exists_chowProperPushforward_of_openComplement_eq_zero P Z₀ hP hZ hU hi hj
    hjdim _ (x - rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a)
    (by rw [map_sub, sub_eq_zero]; exact ha)
  have hzS : chowProperPushforward K _ hZ hP (Z₀.inclusionOver P) hi z ∈
      S (e + ((m + 1 : ℕ) : ℤ)) := by
    have : z ∈ (S (e + ((m + 1 : ℕ) : ℤ))).comap
        (chowProperPushforward K _ hZ hP (Z₀.inclusionOver P) hi) := by
      rw [hT]
      exact Submodule.mem_top
    exact Submodule.mem_comap.mp this
  rw [hz] at hzS
  have := add_mem hzS (hSpr e a)
  rwa [sub_add_cancel] at this

end HodgeAtoms.Stack

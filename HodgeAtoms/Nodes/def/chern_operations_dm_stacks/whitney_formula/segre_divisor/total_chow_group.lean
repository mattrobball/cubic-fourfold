module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import Mathlib.Algebra.DirectSum.Module
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Transport along an equality of degrees does not change the element of the direct sum. -/
theorem directSum_lof_cast {A : ℤ → Type*} [∀ d, AddCommGroup (A d)] [∀ d, Module ℚ (A d)]
    {a b : ℤ} (h : a = b) (x : A a) :
    DirectSum.lof ℚ ℤ A b (cast (congrArg A h) x) = DirectSum.lof ℚ ℤ A a x := by
  subst h
  rfl

/-- The total rational Chow group is spanned by the classes of integral closed substacks. -/
theorem totalChow_span_generators {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y) :
    Submodule.span ℚ {g : DirectSum ℤ (rationalChowGroup Y.X) |
      ∃ (m : ℤ) (W : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
        g = DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m
          ((rationalChowQuotientComparison Y hY m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single W 1)))} = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro y -
  induction y using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | of m a =>
    let c := (rationalChowQuotientComparison Y hY m).exists.choose
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (c.symm a)
    have ha : a = c (Submodule.Quotient.mk z) := (c.apply_symm_apply a).symm.trans
      (congrArg c hz.symm)
    rw [ha]
    clear hz ha
    let f : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m →ₗ[ℚ]
        DirectSum ℤ (rationalChowGroup Y.X) :=
      (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) m).comp
        (c.toLinearMap.comp (rationalEquivalenceSubspace K Y hY m).mkQ)
    change f z ∈ _
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single W q =>
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, W, rfl⟩)

/-- In the total Chow group, the first Chern operation of a pulled-back rank-one module on a
flat pullback is the flat pullback of the first Chern operation. -/
theorem firstChernChowOperation_flatPullback_toEtale_lof {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks g.left n) (B : StackFiniteLocallyFreeModule Y.X)
    [hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    [hB' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left B))]
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (m + (n : ℤ) - 1)
        (firstChernChowOperation X hX
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left B)) (m + (n : ℤ))
          (rationalChowFlatPullback hX hY g hg n hn m γ)) =
      DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (m - 1 + (n : ℤ))
        (rationalChowFlatPullback hX hY g hg n hn (m - 1)
          (firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale B) m γ)) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_pullback_iso g.left hY.1 hX.1 B
  have hinv := isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1
    (stackFiniteLocallyFree_toEtale B) hB
  have h := firstChow_flatPullback hX hY g hg n hn (stackFiniteLocallyFree_toEtale B) m γ
  have h' := (LinearMap.congr_fun (@firstChernChowOperation_iso K _ X hX _ _ hinv hB' e (m + (n : ℤ)))
    (rationalChowFlatPullback hX hY g hg n hn m γ)).symm.trans h
  exact (congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup X.X) (m + (n : ℤ) - 1)) h').trans
    (directSum_lof_cast (A := rationalChowGroup X.X) (by omega) _)

end HodgeAtoms.Stack

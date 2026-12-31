module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

/-- A coefficient formula in terms of normalization divisors suffices for
the comparison of a pushed fundamental class with a second fundamental class. -/
theorem regularSpecialization_principalSum {K : Type} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (u : StackOver.Hom X Y) (hu : IsProperMorphismDMStacks hX hY u)
    (A : ClosedSubstack X.X) (B : ClosedSubstack Y.X) (d : ℤ)
    (h : ∃ (n : ℕ) (q : Fin n → ℚ) (W : Fin n → IntegralClosedSubstack Y)
      (hw : ∀ j, (W j).dimension =
        if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
      (ν : ∀ j, normalizationDatum Y (W j))
      (f : ∀ j, (substackFunctionField Y (W j))ˣ),
      ∀ Z, cyclePushforward hX hY u hu d
          (closedSubstackFundamentalCycle_existsUnique X hX A d).exists.choose Z -
        (closedSubstackFundamentalCycle_existsUnique Y hY B d).exists.choose Z =
        ∑ j, q j * cyclePushforward
          ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
            (ν j).sourceWhole.isFiniteType⟩ hY
          (show (ν j).source.toOver ⟶ Y.toOver from
            (ν j).nu ≫ ClosedSubstack.inclusionOver Y (W j).W)
          (normalization_pushforward_proper Y (W j) (ν j)) d
          (principalDivisor K Y d (W j) (hw j) (ν j) (f j)) Z) :
    chowProperPushforward K d hX hY u hu (closedSubstackFundamentalChowClass X hX A d) =
      closedSubstackFundamentalChowClass Y hY B d := by
  classical
  obtain ⟨n, q, W, hw, ν, f, coeff⟩ := h
  let α := (closedSubstackFundamentalCycle_existsUnique X hX A d).exists.choose
  let β := (closedSubstackFundamentalCycle_existsUnique Y hY B d).exists.choose
  let z := fun j : Fin n => cyclePushforward
    ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
      (ν j).sourceWhole.isFiniteType⟩ hY
    (show (ν j).source.toOver ⟶ Y.toOver from
      (ν j).nu ≫ ClosedSubstack.inclusionOver Y (W j).W)
    (normalization_pushforward_proper Y (W j) (ν j)) d
    (principalDivisor K Y d (W j) (hw j) (ν j) (f j))
  have eq : cyclePushforward hX hY u hu d α - β = ∑ j, q j • z j := by
    ext Z
    rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
    exact coeff Z
  unfold closedSubstackFundamentalChowClass
  rw [chowProperPushforward_cycleClass]
  apply congrArg (rationalChowQuotientComparison Y hY d).exists.choose
  apply (Submodule.Quotient.eq _).mpr
  rw [eq, rationalEquivalenceSubspace_eq]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨W j, hw j, ν j, f j, rfl⟩

end HodgeAtoms.Stack

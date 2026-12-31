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

/-- Extract finite principal coefficients after changing the representative
of a fundamental Chow class. -/
theorem regularSpecialization_principalCoefficients {K : Type} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (u : StackOver.Hom X Y) (hu : IsProperMorphismDMStacks hX hY u)
    (A : ClosedSubstack X.X) (B : ClosedSubstack Y.X) (d : ℤ)
    (h : chowProperPushforward K d hX hY u hu (closedSubstackFundamentalChowClass X hX A d) =
      closedSubstackFundamentalChowClass Y hY B d) :
    ∃ (n : ℕ) (q : Fin n → ℚ) (W : Fin n → IntegralClosedSubstack Y)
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
          (principalDivisor K Y d (W j) (hw j) (ν j) (f j)) Z := by
  classical
  let α := (closedSubstackFundamentalCycle_existsUnique X hX A d).exists.choose
  let β := (closedSubstackFundamentalCycle_existsUnique Y hY B d).exists.choose
  change chowProperPushforward K d hX hY u hu
    ((rationalChowQuotientComparison X hX d).exists.choose (Submodule.Quotient.mk α)) =
    (rationalChowQuotientComparison Y hY d).exists.choose (Submodule.Quotient.mk β) at h
  rw [chowProperPushforward_cycleClass] at h
  have he := (Submodule.Quotient.eq _).mp
    ((rationalChowQuotientComparison Y hY d).exists.choose.injective h)
  rw [rationalEquivalenceSubspace_eq, Submodule.mem_span_iff_exists_finset_subset] at he
  obtain ⟨c, t, ht, _, hc⟩ := he
  let n := Fintype.card t
  let e : Fin n ≃ t := (Fintype.equivFin t).symm
  choose W hw ν f hf using fun j : Fin n => ht (e j).property
  refine ⟨n, fun j => c (e j).val, W, hw, ν, f, fun Z => ?_⟩
  have heq : ∑ j, c (e j).val • (e j).val = cyclePushforward hX hY u hu d α - β := by
    refine (Equiv.sum_comp e (fun y : t => c y.val • y.val)).trans ?_
    exact (Finset.sum_finset_coe (fun y => c y • y) t).trans hc
  change (cyclePushforward hX hY u hu d α - β) Z = _
  rw [← heq, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact congrArg (fun z => c (e j).val * z Z) (hf j)

end HodgeAtoms.Stack

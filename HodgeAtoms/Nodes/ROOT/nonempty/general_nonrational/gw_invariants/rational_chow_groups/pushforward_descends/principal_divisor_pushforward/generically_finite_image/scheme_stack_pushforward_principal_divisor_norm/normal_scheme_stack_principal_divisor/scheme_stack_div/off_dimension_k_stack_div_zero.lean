module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.«def».chow.stack_div.api
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Away from dimension `k` the stack principal coefficient vanishes: if the closure of the
anchoring point `ξ` has dimension `k + 1` (is the image of an étale surjective atlas of a whole
integral closed substack `SW` of dimension `k + 1`), then at a stack point induced by a scheme
point `y` of `S` that is not itself `k`-dimensional, `div ξ g` vanishes. -/
@[blueprint "normal_scheme_stack_stack_div_eq_zero_off_dimension_k"]
theorem normalSchemeStack_stackDiv_eq_zero_offDimensionK {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (hS_dim : topologicalKrullDim S = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (hSW_dim : SW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) SW.W.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left))) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∀ (g : (functionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ)ˣ)
      (y : S),
      ¬ (∃ m : ℕ, @height _ (specializationPreorder
        (StackPoints (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X))
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) = m ∧
        (m : ℤ) = k) →
      div (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ g
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) = 0 := by
  intro g y hd
  let X : StackOver (Spec (.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
  have hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
    have := @schemeStackOver_dm_ft (Spec (.of K))
      (Over.mk (S ↘ (Spec (.of K))))
      (by change IsSeparated (S ↘ Spec (.of K)); infer_instance)
      (by change LocallyOfFiniteType (S ↘ Spec (.of K)); infer_instance)
      (by change QuasiCompact (S ↘ Spec (.of K)); infer_instance)
    exact this
  have hξh : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m := by
    obtain ⟨m, hm, -⟩ :=
      (pointHeight_iff_substackDimension X hX (k + 1) ξ).mpr
        ⟨SW, U, t, hSW_dim, ht, hts, hξ⟩
    exact ⟨m, hm⟩
  by_contra hne
  obtain ⟨n, hn, hξn⟩ := div_nonzero_height_succ X hX ξ _ hξh g hne
  have hξk : @height _ (specializationPreorder (StackPoints X.X)) ξ =
      (((k + 1).toNat) : ℕ∞) := by
    obtain ⟨m, hm, hmk⟩ :=
      (pointHeight_iff_substackDimension X hX (k + 1) ξ).mpr
        ⟨SW, U, t, hSW_dim, ht, hts, hξ⟩
    rw [hm]
    have hmnn : (0 : ℤ) ≤ (m : ℤ) := by omega
    have hm_eq : m = (k + 1).toNat := by
      have : (m : ℤ) = ((k + 1).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k + 1)]; exact hmk
      exact Int.ofNat_inj.mp this
    rw [hm_eq]
  have : (n : ℤ) = k := by
    have hn1 : ((n + 1 : ℕ) : ℕ∞) = (((k + 1).toNat) : ℕ∞) := by
      rw [← hξn, hξk]
    have hcast : n + 1 = (k + 1).toNat := by exact_mod_cast hn1
    have hkz : ((k + 1).toNat : ℤ) = k + 1 :=
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k + 1)
    have hnat : ((n + 1 : ℕ) : ℤ) = k + 1 := by rw [hcast, hkz]
    push_cast at hnat
    omega
  exact hd ⟨n, hn, this⟩

end HodgeAtoms.Stack

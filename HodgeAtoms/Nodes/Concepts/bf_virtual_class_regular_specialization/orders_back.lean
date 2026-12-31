module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.normalization_chart_branch_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_chart_cycle_pushforward
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_generic_point

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order TensorProduct
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

/-- Read the pushforward of a specified normalization divisor as
orders of a single generic unit on every étale chart. -/
theorem regularSpecialization_orderOfPrincipal {K : Type} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (d : ℤ) (hd : 0 ≤ d)
    (W : IntegralClosedSubstack X)
    (hw : W.dimension = if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ) :
    ∃ (ξ : StackPoints X.X) (g : (functionField X.X ξ)ˣ),
      (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧
        (m : ℤ) = d + 1) ∧
      ∀ (U : Scheme.{0}) [IsLocallyNoetherian U]
        (p : StackInGroupoids.Hom (schemeStack U) X.X),
        IsRepresentableWith (HoldsViaSome @Etale) p →
        ∀ x : U, (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
          (StackPoints.ofScheme p x) = m ∧ (m : ℤ) = d) →
        rationalCyclePointCoefficient (StackPoints.ofScheme p x)
          ((rationalCycleBasisComparison X hX d).choose
            (cyclePushforward
              ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
                ν.sourceWhole.isFiniteType⟩ hX
              (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
              (normalization_pushforward_proper X W ν) d (principalDivisor K X d W hw ν f))) =
          (ordAtlas p x g.val : ℚ) := by
  classical
  obtain ⟨ξ, hξ⟩ := rationalCycleBasisGenericPoint X hX W
  obtain ⟨T, t, ht, hs⟩ := W.etaleAtlas_exists
  have he := hξ T t ht hs
  obtain ⟨a, ha, hpoints, horders⟩ :=
    normalizationField_branchSum X hX d hd W hw T t ht hs ξ he
  refine ⟨ξ, Units.map a.toMonoidHom f,
    (pointHeight_iff_substackDimension X hX (d + 1) ξ).mpr ⟨W, T, t, hw, ht, hs, he⟩, ?_⟩
  intro U _ p hp x hx
  obtain ⟨F, hF, r, hr⟩ := hpoints (StackPoints.ofScheme p x)
  letI : Field F := hF
  obtain ⟨hfin, _⟩ := horders ν f
  have hrx := hx
  rw [← hr] at hrx
  have hpush := cyclePushforward_coefficient_finite
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩ hX _
    (normalization_pushforward_proper X W ν) d _
    (rationalCycleBasisComparison X hX d).choose_spec hfin
    (principalDivisor K X d W hw ν f) F r hrx
  dsimp only at hpush
  rw [hr] at hpush
  have hlocal := model_ordAtlas_eq_weightedBranchSum X hX d hd W hw T t ht hs ξ he
    a ha ν f p hp x r hr hx
  exact hpush.trans hlocal.symm

/-- Convert a finite sum of prescribed normalization divisors into
an order identity on every étale chart. -/
theorem regularSpecialization_ordersOfCoefficients {K : Type} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (d : ℤ) (hd : 0 ≤ d) (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (n : ℕ) (q : Fin n → ℚ)
    (W : Fin n → IntegralClosedSubstack X)
      (hw : ∀ j, (W j).dimension =
        if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
      (ν : ∀ j, normalizationDatum X (W j))
      (f : ∀ j, (substackFunctionField X (W j))ˣ )
  (h : ∀ Z, z Z = ∑ j, q j * cyclePushforward
          ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
            (ν j).sourceWhole.isFiniteType⟩ hX
          (show (ν j).source.toOver ⟶ X.toOver from
            (ν j).nu ≫ ClosedSubstack.inclusionOver X (W j).W)
          (normalization_pushforward_proper X (W j) (ν j)) d
          (principalDivisor K X d (W j) (hw j) (ν j) (f j)) Z) :
    ∃ (ξ : Fin n → StackPoints X.X) (g : ∀ j, (functionField X.X (ξ j))ˣ),
      (∀ j, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) (ξ j) = m ∧
        (m : ℤ) = d + 1) ∧
      ∀ (U : Scheme.{0}) [IsLocallyNoetherian U]
        (p : StackInGroupoids.Hom (schemeStack U) X.X),
        IsRepresentableWith (HoldsViaSome @Etale) p →
        ∀ x : U, (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X))
          (StackPoints.ofScheme p x) = m ∧ (m : ℤ) = d) →
        rationalCyclePointCoefficient (StackPoints.ofScheme p x)
          ((rationalCycleBasisComparison X hX d).choose z) =
            ∑ j, q j * (ordAtlas p x (g j).val : ℚ) := by
  classical
  choose ξ g hg using fun j =>
    regularSpecialization_orderOfPrincipal X hX d hd (W j) (hw j) (ν j) (f j)
  refine ⟨ξ, g, fun j => (hg j).1, ?_⟩
  intro U hU p hp x hx
  let c := fun j : Fin n => cyclePushforward
    ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
      (ν j).sourceWhole.isFiniteType⟩ hX
    (show (ν j).source.toOver ⟶ X.toOver from
      (ν j).nu ≫ ClosedSubstack.inclusionOver X (W j).W)
    (normalization_pushforward_proper X (W j) (ν j)) d
    (principalDivisor K X d (W j) (hw j) (ν j) (f j))
  have heq : z = ∑ j, q j • c j := by
    ext Z
    rw [h, Finsupp.finsetSum_apply]
    rfl
  rw [heq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  exact congrArg (q j * ·) ((hg j).2 U p hp x hx)

end HodgeAtoms.Stack

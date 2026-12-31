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

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order TensorProduct
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

/-- A unit at a stack point of dimension d+1 yields a single normalized
principal cycle computing its orders simultaneously on all étale charts. -/
theorem regularSpecialization_atlasOrders {K : Type} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (d : ℤ) (hd : 0 ≤ d) (ξ : StackPoints X.X)
    (hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧
      (m : ℤ) = d + 1)
    (g : (functionField X.X ξ)ˣ) :
    ∃ (W : IntegralClosedSubstack X)
      (hW : W.dimension = if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
      (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ),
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
              (normalization_pushforward_proper X W ν) d (principalDivisor K X d W hW ν f))) =
          (ordAtlas p x g.val : ℚ) := by
  classical
  obtain ⟨W, T, t, hw, ht, hs, he⟩ :=
    (pointHeight_iff_substackDimension X hX (d + 1) ξ).mp hξ
  obtain ⟨a, ha, hpoints, horders⟩ :=
    normalizationField_branchSum X hX d hd W hw T t ht hs ξ he
  let ν := Classical.choice (dmStackNormalization_exists K X W)
  let f := Units.map a.symm.toMonoidHom g
  have hfg : Units.map a.toMonoidHom f = g :=
    Units.ext (a.apply_symm_apply g.val)
  refine ⟨W, hw, ν, f, ?_⟩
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
  rw [hfg] at hlocal
  exact hpush.trans hlocal.symm

/-- To certify a finite sum of normalization divisors it suffices to measure
the orders of the same generic units on one étale lift of each degree-d point. -/
theorem regularSpecialization_of_chartOrders {K : Type} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (d : ℤ) (hd : 0 ≤ d) (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (n : ℕ) (q : Fin n → ℚ) (ξ : Fin n → StackPoints X.X)
    (hξ : ∀ j, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) (ξ j) = m ∧
      (m : ℤ) = d + 1)
    (g : ∀ j, (functionField X.X (ξ j))ˣ)
    (h : ∀ η : StackPoints X.X,
      (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧ (m : ℤ) = d) →
      ∃ (U : Scheme.{0}) (hU : IsLocallyNoetherian U),
        letI := hU
        ∃ (p : StackInGroupoids.Hom (schemeStack U) X.X) (x : U),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧ StackPoints.ofScheme p x = η ∧
        rationalCyclePointCoefficient η ((rationalCycleBasisComparison X hX d).choose z) =
          ∑ j, q j * (ordAtlas p x (g j).val : ℚ)) :
    ∃ (W : Fin n → IntegralClosedSubstack X)
      (hw : ∀ j, (W j).dimension =
        if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
      (ν : ∀ j, normalizationDatum X (W j))
      (f : ∀ j, (substackFunctionField X (W j))ˣ),
      ∀ Z, z Z = ∑ j, q j * cyclePushforward
          ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
            (ν j).sourceWhole.isFiniteType⟩ hX
          (show (ν j).source.toOver ⟶ X.toOver from
            (ν j).nu ≫ ClosedSubstack.inclusionOver X (W j).W)
          (normalization_pushforward_proper X (W j) (ν j)) d
          (principalDivisor K X d (W j) (hw j) (ν j) (f j)) Z := by
  classical
  choose W hw ν f hf using fun j =>
    regularSpecialization_atlasOrders X hX d hd (ξ j) (hξ j) (g j)
  let c := fun j : Fin n => cyclePushforward
    ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
      (ν j).sourceWhole.isFiniteType⟩ hX
    (show (ν j).source.toOver ⟶ X.toOver from
      (ν j).nu ≫ ClosedSubstack.inclusionOver X (W j).W)
    (normalization_pushforward_proper X (W j) (ν j)) d
    (principalDivisor K X d (W j) (hw j) (ν j) (f j))
  have heq : z = ∑ j, q j • c j := by
    apply (rationalCycleBasisComparison X hX d).choose.injective
    apply rationalCyclePointCoefficient_ext
    intro η
    by_cases hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
        (m : ℤ) = d
    · obtain ⟨U, hU, p, x, hp, rfl, hm⟩ := h η hη
      let _ := hU
      rw [hm, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, map_smul, smul_eq_mul]
      exact congrArg (q j * ·) (hf j U p hp x hη).symm
    · have hzero (v : ℚ ⊗[ℤ] cyclesOfDimension X.X d) :
          rationalCyclePointCoefficient η v = 0 := by
        refine TensorProduct.inductionOn v ?_ ?_
        · intro r β
          have hv : β.1 η = 0 := by
            by_contra hne
            exact hη (β.2 hne)
          simp [hv]
        · intro v w hv hw'
          simp [hv, hw']
      rw [hzero, hzero]
  refine ⟨W, hw, ν, f, fun Z => ?_⟩
  rw [heq, Finsupp.finsetSum_apply]
  rfl

end HodgeAtoms.Stack

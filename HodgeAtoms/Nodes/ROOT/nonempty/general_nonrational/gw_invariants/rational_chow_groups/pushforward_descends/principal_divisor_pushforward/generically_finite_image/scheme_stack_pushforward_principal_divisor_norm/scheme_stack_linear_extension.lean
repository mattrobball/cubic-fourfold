module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.scheme_stack_single_pushforward_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Linear extension from the single-generator case: for an arbitrary rational cycle `z'` the
point coefficient of the pushforward is the finsum over the scheme fibre weighted by
residue degrees. -/
@[blueprint "generically_finite_image.scheme_stack_linear_extension"]
theorem schemeStack_cyclePushforward_linear_height {K : Type u} [Field K]
    (k : ℤ)
    (S₁ S₂ : Scheme.{u}) [S₁.Over (Spec (.of K))] [S₂.Over (Spec (.of K))]
    [IsSeparated (S₁ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₁ ↘ Spec (.of K))]
    [QuasiCompact (S₁ ↘ Spec (.of K))]
    [IsSeparated (S₂ ↘ Spec (.of K))]
    [LocallyOfFiniteType (S₂ ↘ Spec (.of K))]
    [QuasiCompact (S₂ ↘ Spec (.of K))]
    (g : S₁ ⟶ S₂) [g.IsOver (Spec (.of K))] [IsProper g]
    (hS₁ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))))
    (hS₂ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (gStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map g))
    (hg_proper : IsProperMorphismDMStacks hS₁ hS₂ gStack)
    (e₁ : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
        hS₁.1 hS₁.2.1 hS₁.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X k))
    (he₁ : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e₁ (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (e₂ : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K)))))
        hS₂.1 hS₂.2.1 hS₂.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X k))
    (he₂ : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₂ ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e₂ (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (z' : rationalCycleGroupDMStack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      hS₁.1 hS₁.2.1 hS₁.2.2 k)
    (y : S₂) :
    rationalCyclePointCoefficient
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S₂).toSchPseudofunctor) y)
      (e₂ (cyclePushforward hS₁ hS₂ gStack hg_proper k z')) =
      ∑ᶠ x ∈ g ⁻¹' {y},
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ z') * (g.residueDegree x : ℚ) := by
  -- Step 1: `S₁` is compact (quasi-compact over `Spec K`), hence `StackPoints X₁`
  -- is compact via the homeomorphism `S₁ ≃ₜ StackPoints (schemeStack S₁)`.
  let X₁ := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K))))).X
  have hcompact_S₁ : IsCompact (Set.univ : Set S₁) := by
    have hpre : (S₁ ↘ Spec (.of K)) ⁻¹' (Set.univ : Set (Spec (.of K))) = Set.univ :=
      Set.preimage_univ
    rw [← hpre]
    exact QuasiCompact.isCompact_preimage (f := S₁ ↘ Spec (.of K)) Set.univ isOpen_univ isCompact_univ
  obtain ⟨eS₁, heS₁, -⟩ := closedInclusion_schemeHomeo S₁
  let eS₁' : S₁ ≃ₜ StackPoints X₁ := eS₁
  have hcompact_stack : IsCompact (Set.univ : Set (StackPoints X₁)) := by
    rw [← Set.image_univ_of_surjective eS₁'.surjective]
    exact hcompact_S₁.image eS₁'.continuous
  -- Step 2: Every integral cycle on `X₁` has finite support.
  have hcycle_fin : ∀ α : cyclesOfDimension X₁ k,
      (Function.support (α.1 : StackPoints X₁ → ℤ)).Finite := by
    intro α
    have hloc : ∀ p : StackPoints X₁,
        ∃ U : Set (StackPoints X₁),
          IsOpen U ∧ p ∈ U ∧ (U ∩ Function.support (α.1 : StackPoints X₁ → ℤ)).Finite := by
      intro p
      obtain ⟨t, ht, hfin⟩ := α.1.supportLocallyFiniteWithinDomain p (Set.mem_univ p)
      obtain ⟨U, hUt, hUopen, hpU⟩ := mem_nhds_iff.mp ht
      exact ⟨U, hUopen, hpU, hfin.subset (Set.inter_subset_inter_left _ hUt)⟩
    choose U hUopen hpU hUfin using hloc
    obtain ⟨s, hs⟩ := hcompact_stack.elim_finite_subcover U hUopen
      (fun p _ => Set.mem_iUnion.mpr ⟨p, hpU p⟩)
    refine (s.finite_toSet.biUnion fun p _ => hUfin p).subset ?_
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_biUnion hp ⟨hxp, hx⟩
  -- Step 3: Every rationalized cycle in `ℚ ⊗[ℤ] cyclesOfDimension X₁ k` has finite
  -- point-coefficient support.
  have htensor_fin : ∀ t : ℚ ⊗[ℤ] cyclesOfDimension X₁ k,
      (Function.support (fun η : StackPoints X₁ =>
        rationalCyclePointCoefficient η t)).Finite := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul q α =>
      refine (hcycle_fin α).subset ?_
      intro η hη
      simp only [Function.mem_support, rationalCyclePointCoefficient_tmul] at hη ⊢
      intro h0
      exact hη (by simp [h0])
    | add t₁ t₂ ht₁ ht₂ =>
      refine (ht₁.union ht₂).subset ?_
      intro η hη
      simp only [Function.mem_support, map_add] at hη
      by_contra hnot
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
      exact hη (by simp [hnot.1, hnot.2])
  -- Step 4: Pulling back along `eS₁`, the summand on the fibre has finite support for every `z`.
  have hsupp_fin : ∀ z : rationalCycleGroupDMStack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S₁ ↘ Spec (.of K)))))
      hS₁.1 hS₁.2.1 hS₁.2.2 k,
      ((g ⁻¹' {y}) ∩ Function.support (fun x : S₁ =>
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ z) * (g.residueDegree x : ℚ))).Finite := by
    intro z
    have hpre_fin : (eS₁' ⁻¹' Function.support (fun η : StackPoints X₁ =>
        rationalCyclePointCoefficient η (e₁ z))).Finite :=
      (htensor_fin (e₁ z)).preimage eS₁'.injective.injOn
    refine hpre_fin.subset ?_
    intro x hx
    change rationalCyclePointCoefficient (eS₁ x) (e₁ z) ≠ 0
    rw [heS₁ x]
    exact left_ne_zero_of_mul hx.2
  -- Helper linearity lemmas for `rationalCyclePointCoefficient` across the `schemeStack` /
  -- `StackOver.ofAlgSpace` definitional equality.
  have hcoeff_zero : ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))]
      (η : StackPoints (schemeStack S)),
      rationalCyclePointCoefficient η
        (0 : ℚ ⊗[ℤ] cyclesOfDimension
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X k) = 0 :=
    fun η => map_zero (rationalCyclePointCoefficient η)
  have hcoeff_add : ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))]
      (η : StackPoints (schemeStack S))
      (t₁ t₂ : ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X k),
      rationalCyclePointCoefficient η (t₁ + t₂) =
        rationalCyclePointCoefficient η t₁ + rationalCyclePointCoefficient η t₂ :=
    fun η t₁ t₂ => map_add (rationalCyclePointCoefficient η) t₁ t₂
  have hcoeff_smul : ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))]
      (η : StackPoints (schemeStack S)) (q : ℚ)
      (t : ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X k),
      rationalCyclePointCoefficient η (q • t) = q • rationalCyclePointCoefficient η t :=
    fun η q t => map_smul (rationalCyclePointCoefficient η) q t
  -- Step 5: Extend linearly from single generators via `Finsupp.induction_linear`.
  refine Finsupp.induction_linear z' ?_ ?_ ?_
  · simp only [map_zero, hcoeff_zero, zero_mul, finsum_zero]
  · intro z₁ z₂ hz₁ hz₂
    rw [map_add, map_add, hcoeff_add, hz₁, hz₂]
    have hadd : ∀ x : S₁,
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ (z₁ + z₂)) * (g.residueDegree x : ℚ) =
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ z₁) * (g.residueDegree x : ℚ) +
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S₁).toSchPseudofunctor) x)
          (e₁ z₂) * (g.residueDegree x : ℚ) := by
      intro x
      rw [map_add, hcoeff_add, add_mul]
    simp_rw [hadd]
    exact (finsum_mem_add_distrib' (hsupp_fin z₁) (hsupp_fin z₂)).symm
  · intro D q
    have hsingle : Finsupp.single D q = q • Finsupp.single D (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, map_smul, hcoeff_smul,
      schemeStack_cyclePushforward_single_height (K := K) k S₁ S₂ g hS₁ hS₂ gStack hg_eq hg_proper
        e₁ he₁ e₂ he₂ D y]
    rw [smul_finsum]
    refine finsum_congr fun x => ?_
    rw [smul_finsum]
    refine finsum_congr fun _ => ?_
    rw [map_smul, hcoeff_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

end HodgeAtoms.Stack

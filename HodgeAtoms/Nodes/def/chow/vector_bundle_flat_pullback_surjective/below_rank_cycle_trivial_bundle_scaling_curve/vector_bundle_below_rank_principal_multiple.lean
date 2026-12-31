module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_witness
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.normal_scheme_principal_cycle_of_coefficients
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.principal_single_of_proper_multiple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.single_generator_point_coefficient
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- In every nonnegative dimension below the fibre rank, a nonzero multiple of an
integral generator is a single normalized principal divisor on the total space. -/
@[blueprint "vector_bundle_below_rank_principal_multiple"]
theorem vectorBundleBelowRankPrincipalMultiple
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (m : ℤ) (hm : m < (r : ℤ))
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧
          0 ≤ m}),
      ∃ (Z : IntegralSubstack.IntegralClosedSubstack V)
        (hZ : Z.dimension =
          if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
        (ν : IntegralSubstack.normalizationDatum V Z)
        (f : (substackFunctionField V Z)ˣ)
        (c : ℚ), c ≠ 0 ∧
        cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩
            hV
            (show ν.source.toOver ⟶ V.toOver from
              ν.nu ≫ ClosedSubstack.inclusionOver V Z.W)
            (normalization_pushforward_proper V Z ν)
            m
            (IntegralSubstack.principalDivisor K V m Z hZ ν f)
          = c • Finsupp.single W (1 : ℚ) := by
  classical
  intro V hV m hm W
  obtain ⟨T, hi, hn, hs, hl, hq, hnoeth, data⟩ :=
    belowRank_translation_witness X hX r E bundle htriv hV m hm W
  let _ := hi
  let _ := hn
  let _ := hs
  let _ := hl
  let _ := hq
  let _ := hnoeth
  let S := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
  obtain ⟨hS, Z, ν, p, hp, D, η, t, hT, htop, hZ, hgen, hdiv, b, hb, hpush⟩ := data
  let e := (rationalCycleBasisComparison S hS m).choose
  let ι := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor)
  have hcoeff : ∀ y : T.left, rationalCyclePointCoefficient (ι y)
      (e (Finsupp.single D (1 : ℚ))) =
      ((TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y : ℤ) : ℚ) := by
    obtain ⟨U, q, hqE, hqS⟩ := D.1.etaleAtlas_exists
    obtain ⟨ξ, α, hξ, huniq, hα, he⟩ :=
      (rationalCycleBasisComparison S hS m).choose_spec D U q hqE hqS
    have heq : ι η = ξ := huniq _ ((hgen U q hqE hqS).trans hξ.symm)
    have hinj : Function.Injective ι := (isHomeomorph_stackPointsOfScheme_id T.left).injective
    intro y
    refine (rationalCyclePointCoefficient_singleGenerator hS m e D ξ α he hα (ι y) 1).trans ?_
    have hy : ι y = ξ ↔ y = η := by rw [← heq, hinj.eq_iff]
    split
    · rename_i h
      symm
      exact (congrArg (fun z : ℤ => (z : ℚ))
        ((hdiv y).trans (if_pos (hy.mp h)))).trans Int.cast_one
    · rename_i h
      symm
      exact (congrArg (fun z : ℤ => (z : ℚ))
        ((hdiv y).trans (if_neg (mt hy.mpr h)))).trans Int.cast_zero
  obtain ⟨g, hg⟩ := normalScheme_principalCycle_of_coefficients T hS m W.2.2 hT
    Z htop hZ ν t (Finsupp.single D (1 : ℚ)) hcoeff
  exact principalSingle_of_proper_multiple hS hV p hp m Z hZ ν g (Finsupp.single W (1 : ℚ))
    (Finsupp.single_ne_zero.mpr one_ne_zero) b hb (by rw [hg]; exact hpush)

end HodgeAtoms.Stack

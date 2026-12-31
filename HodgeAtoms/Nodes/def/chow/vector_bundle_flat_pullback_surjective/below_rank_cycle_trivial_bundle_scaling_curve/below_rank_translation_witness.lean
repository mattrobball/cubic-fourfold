module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_finite_cover
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_map
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_whole_normalization
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_pushforward

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- In a trivial bundle a cycle below the rank can be reached from the single simple
zero of a rational function on a normal scheme proper over the total space. -/
@[blueprint "below_rank_translation_witness"]
theorem belowRank_translation_witness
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
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
      ∃ (T : Over (Spec (CommRingCat.of K)))
        (hi : IsIntegral T.left) (_ : IsNormalScheme T.left) (_ : IsSeparated T.hom)
        (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom) (hnoeth : IsLocallyNoetherian T.left),
        letI : IsIntegral T.left := hi
        letI : IsLocallyNoetherian T.left := hnoeth
        let S := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
        ∃ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack S)
          (Z : IntegralSubstack.IntegralClosedSubstack S)
          (_ : IntegralSubstack.normalizationDatum S Z)
          (p : StackOver.Hom S V) (hp : IsProperMorphismDMStacks hS hV p)
          (D : {D : IntegralSubstack.IntegralClosedSubstack S //
            D.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
          (η : T.left) (t : T.left.functionFieldˣ),
          topologicalKrullDim T.left =
            (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) ∧
          Z.W.objects.prop = ⊤ ∧
          Z.dimension = (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) ∧
          (∀ (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) D.1.W.toStack),
            IsRepresentableWith (HoldsViaSome @Etale) q →
            IsRepresentableWith (HoldsViaSome @Surjective) q →
            closure {(StackPoints.ofScheme
                (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) η)} =
              Set.range (StackPoints.ofScheme
                (q.vcomp (ClosedSubstack.inclusionOver S D.1.W).left))) ∧
          (∀ y : T.left, TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y =
            if y = η then 1 else 0) ∧
          ∃ b : ℚ, b ≠ 0 ∧ cyclePushforward hS hV p hp m (Finsupp.single D (1 : ℚ)) =
            b • Finsupp.single W (1 : ℚ) := by
  intro V hV m hm W
  obtain ⟨N, ι, hNint, hNnorm, hcover⟩ :=
    belowRankTranslationFiniteCover X hX r E bundle htriv hV m hm W
  obtain ⟨T, hi, hn, hs, hl, hq, hnoeth, hS, p, hp, D, η, t, r, hdimT, hgen, hdiv, hr,
    hcomm, hdense, hgenfin⟩ :=
    belowRankTranslationMap X hX r E bundle htriv hV m hm W N hNint hNnorm ι hcover
  obtain ⟨hS', Z, ν, htop, hZdim⟩ :=
    belowRankTranslationWholeNormalization T hi hn hs hl hq hnoeth m hdimT
  obtain ⟨b, hb, hpush⟩ :=
    belowRankTranslationPushforward hS hV p hp m D W r hr hcomm hdense hgenfin
  exact ⟨T, hi, hn, hs, hl, hq, hnoeth, hS', Z, ν, p, hp, D, η, t, hdimT, htop, hZdim,
    hgen, hdiv, b, hb, hpush⟩

end HodgeAtoms.Stack

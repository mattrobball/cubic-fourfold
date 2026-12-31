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
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_cover_dimension
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_scheme
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_realization
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_zero_section
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Step of `belowRank_translation_witness`: from a finite normal scheme cover of a
below-rank integral substack of a trivial bundle, translation in one fibre coordinate
after a Noether-normalization change of coordinates gives a normal integral scheme
of dimension `m + 1`, a proper morphism to the total space, and the zero-fibre
substack whose generic point carries the simple divisor. -/
@[blueprint "below_rank_translation_map"]
theorem belowRankTranslationMap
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
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
      (N : Over (Spec (CommRingCat.of K)))
      (hNint : IsIntegral N.left) (hNnorm : IsNormalScheme N.left)
      (ι : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
        (W.1.W.toStackOver V))
      (hcover : IsFiniteSurjectiveSchemeCoverDMStack (W.1.W.toStackOver V) N ι),
      ∃ (T : Over (Spec (CommRingCat.of K)))
        (hi : IsIntegral T.left) (_ : IsNormalScheme T.left) (_ : IsSeparated T.hom)
        (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom) (hnoeth : IsLocallyNoetherian T.left),
        letI : IsIntegral T.left := hi
        letI : IsLocallyNoetherian T.left := hnoeth
        let S := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
        ∃ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack S)
          (p : StackOver.Hom S V) (hp : IsProperMorphismDMStacks hS hV p)
          (D : {D : IntegralSubstack.IntegralClosedSubstack S //
            D.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
          (η : T.left) (t : T.left.functionFieldˣ)
          (r : StackOver.Hom (D.1.W.toStackOver S) (W.1.W.toStackOver V)),
          topologicalKrullDim T.left =
            (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) ∧
          (∀ (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) D.1.W.toStack),
            IsRepresentableWith (HoldsViaSome @Etale) q →
            IsRepresentableWith (HoldsViaSome @Surjective) q →
            closure {(StackPoints.ofScheme
                (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) η)} =
              Set.range (StackPoints.ofScheme
                (q.vcomp (ClosedSubstack.inclusionOver S D.1.W).left))) ∧
          (∀ y : T.left, TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y =
            if y = η then 1 else 0) ∧
          IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S D.1)
            (closedSubstack_inherits_stack_properties V W.1) r ∧
          Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
                W.1.W.toStack.toSchPseudofunctor from r.left) ≫
              (show W.1.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
                (W.1.W.inclusionOver V).left)) ≅
            (show D.1.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
                (D.1.W.inclusionOver S).left) ≫
              (show S.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from p.left)) ∧
          @Dense (dmFiniteTypeProperStacks.points W.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
            {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points W.1.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
          ∃ (F : Type u) (hF : Field F)
            (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.1.W.toStack),
            closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
            ∃ (R : SpaceRep r.left rV) (U : Scheme.{u}) (e : yoneda.obj U ≅ R.space),
              IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
  intro V hV m hm W N hNint hNnorm ι hcover
  have hNdim : topologicalKrullDim N.left = WithBot.some (Int.toNat m : ℕ∞) :=
    belowRankTranslationCoverDimension hV m W.2.2 W N hNint ι hcover
  obtain ⟨T, hi, hn, hs, hl, hq, hnoeth, z, η, t, hz, hzOver, j, hdimT, hdiv, hη,
    hjfin, hjz⟩ :=
    belowRankTranslationRealization X hX r E bundle htriv hV m hm W N hNint hNnorm ι hcover
  let S : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
  obtain ⟨hS, D, e, hze, hgen⟩ :=
    belowRankTranslationZeroSection N T hNint hNnorm hi hn hs hl hq m W.2.2 hNdim
      hdimT z hz hzOver η hη
  have hp' : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q))) j.left := by
    rcases hjfin with ⟨hg1, hg2, h⟩
    refine ⟨hg1, hg2, ?_⟩
    intro T' t'
    obtain ⟨R, hR⟩ := h T' t'
    exact ⟨R, hR.2⟩
  have hp : IsProperMorphismDMStacks hS hV j := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isProperMorphismDMStacks_of_representable_finite_qc hS hV j hp'
    · exact isProperMorphismDMStacks_of_representable_finite_lft hS hV j hp'
    · exact isProperMorphismDMStacks_of_representable_finite_separated hS hV j hp'
    · exact isProperMorphismDMStacks_of_representable_finite_closed hS hV j hp'
  obtain ⟨hjzIso⟩ := hjz
  have hcomm0 := Nonempty.intro
    ((@eqToIso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun φ => Pseudofunctor.StrongTrans.vcomp φ j.left) hze)).trans hjzIso)
  obtain ⟨hr, hcomm, hdense, hgenfin⟩ :=
    belowRankTranslationCover hV W.1 N ι hcover S hS D.1 j e hcomm0
  refine ⟨T, hi, hn, hs, hl, hq, hnoeth, ?_⟩
  dsimp only
  refine ⟨hS, j, hp, D, η, t,
    (show (D.1.W.toStackOver S).toOver ⟶ (W.1.W.toStackOver V).toOver from e.hom ≫ ι),
    hdimT, hgen, hdiv, hr, hcomm, hdense, hgenfin⟩

end HodgeAtoms.Stack

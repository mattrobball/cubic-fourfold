module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.localization_glue_abstract
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.localization_glue_equiv_transport
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.localization_glue_closed_equiv
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.localization_glue_open_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Gluing below-rank vanishing along a closed/open decomposition of the base: given a
rank-`r` bundle total space `V → Y`, a closed substack `Z₀` of `Y` with open complement
`U`, the pulled-back bundles over `Z₀` and over `U` whose total spaces are the
2-Cartesian base changes of `V` (closed piece and open piece of `V`), if every integral
cycle of dimension `d + r` with `d < 0` is rationally trivial on both pieces, then it is
rationally trivial on `V`. The proof is the Chow localization sequence for `V` along the
preimage of `Z₀`: the restriction of `[W]` to the open piece is the fundamental cycle of
`W ∩ V_U` (or zero), hence rationally trivial there, so exactness writes `[W]` as a
pushforward from the closed piece, where it is rationally trivial by assumption. This is
the gluing step of `vector_bundle_below_rank_cycle_trivial_bundle.localization`. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.glue"]
theorem vectorBundleBelowRankCycleLocalizationGlue
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E)
    (Z₀ : ClosedSubstack Y.X)
    (hZ : IsDeligneMumford (Z₀.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver Y) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver Y))
    (hU : IsDeligneMumford ((Z₀.openComplement Y).1).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ((Z₀.openComplement Y).1) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ((Z₀.openComplement Y).1))
    (bundle_Z : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.toStackOver Y).X hZ.1 r
      (stackFiniteLocallyFree_pullback (Z₀.inclusionOver Y).left E))
    (φZ : StackOver.Hom ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩
      ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩)
    (sqZ : TwoCartesianSquare bundle.proj (Z₀.inclusionOver Y).left)
    (hsqZapex : sqZ.apex = bundle_Z.total.toSchPseudofunctor)
    (hsqZfst : HEq sqZ.fst φZ.left)
    (hsqZsnd : HEq sqZ.snd bundle_Z.proj)
    (bundle_U : AlgebraicVectorBundleTotalSpaceZeroSection ((Z₀.openComplement Y).1).X hU.1 r
      (stackFiniteLocallyFree_pullback (Z₀.openComplement Y).2.left E))
    (φU : StackOver.Hom
      ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩
      ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩)
    (sqU : TwoCartesianSquare bundle.proj (Z₀.openComplement Y).2.left)
    (hsqUapex : sqU.apex = bundle_U.total.toSchPseudofunctor)
    (hsqUfst : HEq sqU.fst φU.left)
    (hsqUsnd : HEq sqU.snd bundle_U.proj)
    (hvanishZ :
      let VZ : StackOver (Spec (CommRingCat.of K)) :=
        ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩
      ∀ (hVZ : IsDeligneMumford VZ.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack VZ ∧
              dmFiniteTypeProperStacks.IsFiniteTypeStack VZ)
          (d : ℤ) (hd : d < 0)
          (W : {W : IntegralSubstack.IntegralClosedSubstack VZ //
            W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
              0 ≤ d + (r : ℤ)}),
            Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K VZ hVZ (d + (r : ℤ)))
    (hvanishU :
      let VU : StackOver (Spec (CommRingCat.of K)) :=
        ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩
      ∀ (hVU : IsDeligneMumford VU.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack VU ∧
              dmFiniteTypeProperStacks.IsFiniteTypeStack VU)
          (d : ℤ) (hd : d < 0)
          (W : {W : IntegralSubstack.IntegralClosedSubstack VU //
            W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
              0 ≤ d + (r : ℤ)}),
            Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K VU hVU (d + (r : ℤ))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack V)
        (d : ℤ) (hd : d < 0)
        (W : {W : IntegralSubstack.IntegralClosedSubstack V //
          W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d + (r : ℤ)}),
          Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
  intro V hV d hd W
  have hDMsepFT_of_equiv : ∀ {A B : StackOver (Spec (CommRingCat.of K))}
      (e : StackOver.Hom A B) (he : e.left.IsFiberwiseEquiv)
      (_hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack A),
      IsDeligneMumford B.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack B ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack B := by
    intro A B e he hA
    have hSep := equivalence_invariance_separated e he hA.2.1
    have hFT := equivalence_invariance_finite_type e he hA.2.2
    refine ⟨⟨hFT.1, ?_⟩, hSep, hFT⟩
    obtain ⟨U₀, p₀, hpe, hps⟩ := hA.1.exists_etale_atlas
    let eF : A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := e.left
    have heInst : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eF.app a).toFunctor.IsEquivalence :=
      fun ⟨⟨S⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he S
    let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ eF heInst
    refine ⟨U₀, p₀ ≫ eF, ?_, ?_⟩
    · refine isRepresentableWith_comp_of_section (HoldsViaSome @Etale) p₀ eF E.inv ?_ E.counit ?_ hpe
      · intro b
        have := heInst ⟨b⟩
        exact ⟨inferInstance, inferInstance⟩
      · intro S
        exact B.X.isGroupoid S
    · refine isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) p₀ eF E.inv ?_ E.counit ?_ hps
      · intro b
        have := heInst ⟨b⟩
        exact ⟨inferInstance, inferInstance⟩
      · intro S
        exact B.X.isGroupoid S
  let WZ : ClosedSubstack V.X := Z₀.inverseImage bundle.proj
  obtain ⟨hWZ, hi⟩ := chowLocalizationClosedProper V WZ hV
  have hWU := chowLocalizationOpenGood V WZ hV
  obtain ⟨hj, hjdim, _⟩ := chowLocalizationOpenFlat V WZ hV
  obtain ⟨eZ, heZ⟩ := vectorBundleBelowRankCycleLocalizationGlueClosedEquiv
    Y hY r E bundle Z₀ bundle_Z φZ sqZ hsqZapex hsqZfst hsqZsnd
  obtain ⟨eU, heU⟩ := vectorBundleBelowRankCycleLocalizationGlueOpenEquiv
    Y hY r E bundle Z₀ bundle_U φU sqU hsqUapex hsqUfst hsqUsnd
  obtain ⟨eZ', heZ'⟩ := equivalence_invariance_inverse eZ heZ
  obtain ⟨eU', heU'⟩ := equivalence_invariance_inverse eU heU
  have hVZ : IsDeligneMumford
      (⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩ :=
    hDMsepFT_of_equiv eZ' heZ' hWZ
  have hVU : IsDeligneMumford
      (⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩ :=
    hDMsepFT_of_equiv eU' heU' hWU
  have hZvan := localizationGlueVanishingEquiv hVZ hWZ eZ heZ (d + (r : ℤ)) W.2.2
    (hvanishZ hVZ d hd)
  have hUvan0 := localizationGlueVanishingEquiv hVU hWU eU heU (d + (r : ℤ)) W.2.2
    (hvanishU hVU d hd)
  have hUvan : ∀ W' : {W' : IntegralSubstack.IntegralClosedSubstack (WZ.openComplement V).1 //
      W'.dimension = WithBot.some (Int.toNat (d + (r : ℤ) + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
        0 ≤ d + (r : ℤ) + ((0 : ℕ) : ℤ)},
      Finsupp.single W' (1 : ℚ) ∈
        rationalEquivalenceSubspace K (WZ.openComplement V).1 hWU (d + (r : ℤ) + ((0 : ℕ) : ℤ)) := by
    have htr : ∀ {a b : ℤ} (_h : a = b),
        (∀ W' : {W' : IntegralSubstack.IntegralClosedSubstack (WZ.openComplement V).1 //
            W'.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a},
          Finsupp.single W' (1 : ℚ) ∈
            rationalEquivalenceSubspace K (WZ.openComplement V).1 hWU a) →
        (∀ W' : {W' : IntegralSubstack.IntegralClosedSubstack (WZ.openComplement V).1 //
            W'.dimension = WithBot.some (Int.toNat b : ℕ∞) ∧ 0 ≤ b},
          Finsupp.single W' (1 : ℚ) ∈
            rationalEquivalenceSubspace K (WZ.openComplement V).1 hWU b) := by
      intro a b h H
      subst h
      exact H
    exact htr (show d + (r : ℤ) = d + (r : ℤ) + ((0 : ℕ) : ℤ) by omega) hUvan0
  exact localizationGlueVanishingSingles V WZ hV hWZ hWU hi hj hjdim (d + (r : ℤ)) W.2.2
    hZvan hUvan W

end HodgeAtoms.Stack

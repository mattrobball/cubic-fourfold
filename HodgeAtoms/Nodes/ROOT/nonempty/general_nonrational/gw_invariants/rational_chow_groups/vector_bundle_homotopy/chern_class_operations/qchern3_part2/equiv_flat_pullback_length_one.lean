module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Fact (b) : for a fibrewise equivalence `e : X ⟶ Y` over a field with inverse
equivalence `ē` satisfying `ē ≫ e ≅ 𝟙`, every inverse-image component `Z` of an
integral closed substack `V` of `Y` along `e` has generic flat-pullback length
`1` along `Z`.

Proof: take an étale surjective atlas `A ⟶ X ×_Y V` and a generic point
`a ∈ A` over the generic point of `Z` (`inverse_image_atlas_exists`,
`atlas_generic_point`). The second projection `X ×_Y V ⟶ V` is a fibrewise
equivalence (`StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd`), hence
representable étale and surjective (`IsRepresentableWith.of_fiberwiseEquiv`),
so the composite `A ⟶ V` is an étale surjective atlas of the integral closed
substack `V` (`compositionRepresentableEtale`,
`compositionRepresentableSurjective`) and `A` is reduced
(`IntegralClosedSubstack.etaleAtlases_reduced`). At the generic point `a` the
stalk has subsingleton spectrum
(`subsingleton_primeSpectrum_stalk_of_isGenericPoint`), so its nilradical,
equal to its maximal ideal in Krull dimension `0`, is `⊥`; the stalk is a
field, of length `1` over itself, which is the coefficient of
`genericComponentLengthCycle` at `a`. -/
@[blueprint "equiv_flat_pullback_length_one"]
theorem hasFlatPullbackLength_one_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (ē : StackOver.Hom Y X) (hēEquiv : ē.left.IsFiberwiseEquiv)
    (hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor))
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent e V Z) :
    HasFlatPullbackLength e V Z 1 := by
  classical
  obtain ⟨A, hA, p, hpE, hpS⟩ := inverse_image_atlas_exists hX hY e V Z hZ
  obtain ⟨a, ha_gen, hgen⟩ := atlas_generic_point hX hY e V Z hZ A p hpE hpS
  have ha_img : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} e.left
          (V.W.inclusionOver Y).left)) a) := hgen
  -- The second projection `X ×_Y V ⟶ V` is a fibrewise equivalence, hence
  -- representable étale and surjective.
  have hsnd_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := StackInGroupoids.twoFiberProduct e.left (V.W.inclusionOver Y).left)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left (V.W.inclusionOver Y).left) :=
    StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd e.left
      (V.W.inclusionOver Y).left heEquiv
  have hIdEtale : ∀ S : Scheme.{u}, HoldsViaSome @Etale (𝟙 (yoneda.obj S)) := by
    intro S
    have hid : (𝟙 (yoneda.obj S)) = yoneda.map (𝟙 S) := by simp
    rw [hid]
    exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 S)).mpr inferInstance
  have hIdSurj : ∀ S : Scheme.{u}, HoldsViaSome @Surjective (𝟙 (yoneda.obj S)) := by
    intro S
    refine ⟨⟨S, yoneda.map (𝟙 S),
      (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff (𝟙 S)).2
        ⟨inferInstance, inferInstance⟩⟩, ?_⟩
    have hpre : yoneda.preimage (yoneda.map (𝟙 S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by
      rw [Category.comp_id]
      exact yoneda.map_injective (by simp)
    show Surjective (yoneda.preimage (yoneda.map (𝟙 S) ≫ 𝟙 (yoneda.obj S)))
    rw [hpre]
    infer_instance
  have hsndE : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left (V.W.inclusionOver Y).left) :=
    IsRepresentableWith.of_fiberwiseEquiv _ hsnd_equiv _ hIdEtale
  have hsndS : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left (V.W.inclusionOver Y).left) :=
    IsRepresentableWith.of_fiberwiseEquiv _ hsnd_equiv _ hIdSurj
  have hqE := compositionRepresentableEtale p
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left (V.W.inclusionOver Y).left) hpE hsndE
  have hqS := compositionRepresentableSurjective p
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left (V.W.inclusionOver Y).left) hpE hpS hsndS
  have hred : IsReduced A := V.etaleAtlases_reduced A
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e.left
      (V.W.inclusionOver Y).left)) hqE hqS
  haveI := hred
  -- The stalk at the generic point `a` is a field.
  have hsub : Subsingleton (PrimeSpectrum (A.presheaf.stalk a)) := by
    refine ⟨fun p q => ?_⟩
    have key : ∀ r : PrimeSpectrum (A.presheaf.stalk a), A.fromSpecStalk a r = a := by
      intro r
      have hmem : A.fromSpecStalk a r ∈ Set.range (A.fromSpecStalk a) := ⟨r, rfl⟩
      rw [Scheme.range_fromSpecStalk] at hmem
      have hη : IsGenericPoint a (closure ({a} : Set A)) :=
        genericPoints.isGenericPoint ⟨a, ha_gen⟩
      have hsub2 : (closure ({a} : Set A) : Set A) ⊆
          closure ({A.fromSpecStalk a r} : Set A) := by
        rw [← hη.def]
        exact closure_minimal
          (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hmem))
          isClosed_closure
      have hgen : IsGenericPoint (A.fromSpecStalk a r) (closure ({a} : Set A)) :=
        ha_gen.eq_of_ge isIrreducible_singleton.closure hsub2
      exact hgen.eq hη
    exact (A.fromSpecStalk a).isEmbedding.injective ((key p).trans (key q).symm)
  have hdim : Ring.KrullDimLE 0 (A.presheaf.stalk a) :=
    Ring.krullDimLE_iff.mpr (by
      simpa [ringKrullDim] using
        Order.krullDim_nonpos_of_subsingleton (α := PrimeSpectrum (A.presheaf.stalk a)))
  haveI := hdim
  have hmax : IsLocalRing.maximalIdeal (A.presheaf.stalk a) = ⊥ := by
    have hredStalk : IsReduced (A.presheaf.stalk a) :=
      AlgebraicGeometry.isReduced_stalk_of_isReduced A a
    rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal (A.presheaf.stalk a)]
    exact nilradical_eq_bot_iff.mpr hredStalk
  haveI : IsSimpleModule (A.presheaf.stalk a) (A.presheaf.stalk a) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨⊥, by rw [← hmax]; infer_instance,
        ⟨(Submodule.quotEquivOfEqBot (⊥ : Submodule (A.presheaf.stalk a)
          (A.presheaf.stalk a)) rfl).symm⟩⟩
  have hlen : Module.length (A.presheaf.stalk a) (A.presheaf.stalk a) = 1 :=
    Module.length_eq_one _ _
  have hcoef : ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) =
      1 := by
    have h1 : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a =
        ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ) := by
      simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, ha_gen]
    rw [h1, hlen]
    simp
  exact (HasFlatPullbackLength_iff e V Z 1).mpr
    ⟨hZ, A, hA, p, hpE, hpS, a, ha_gen, ha_img, hcoef.symm⟩

end HodgeAtoms.Stack

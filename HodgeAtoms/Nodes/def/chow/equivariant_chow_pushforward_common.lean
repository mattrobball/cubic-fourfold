module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.commonMixedMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.closed_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.cartesian_comp_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp



/-- Given two Edidin--Graham stable pairs `a` and `b` of `Z` that are also stable for `Y`, the
mixed proper maps of the two pairs over the same quotient square admit a common comparison map
from the 2-fibre product of the mixed spaces of `Z` to that of `Y`: it is 2-Cartesian on both
sides and proper. -/
theorem commonComparison_exists (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ)
    (a b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (ha : Y.toStackOver.chowDimension - i < (a.codim : ℤ))
    (hb : Y.toStackOver.chowDimension - i < (b.codim : ℤ)) :
    let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
    let qY := stackActionQuotientForget Tgrp Y.stack Y.action
    let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      (⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    let bY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    ∃ L : StackOver.Hom (a.common b qZ) (aY.common bY qY),
      IsTwoCartesian L.left (a.commonFst b qZ).left (aY.commonFst bY qY).left
        (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
          Y.stack Y.action f).left ∧
      IsTwoCartesian L.left (a.commonSnd b qZ).left (aY.commonSnd bY qY).left
        (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action b.classifying
          Y.stack Y.action f).left ∧
      IsProperMorphismDMStacks
        ((Z.comparisons i).comparisonDM a b)
        ((Y.comparisons i).comparisonDM aY bY) L := by
  classical
  dsimp only
  let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
  let qY := stackActionQuotientForget Tgrp Y.stack Y.action
  let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  let bY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
    ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩
  let pa := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
    Y.stack Y.action f
  let pb := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action b.classifying
    Y.stack Y.action f
  let F := equivariantQuotientMap Z Y f
  have hsqA : IsTwoCartesian (a.toQuotient qZ).left pa.left F (aY.toQuotient qY).left :=
    mixedQuotientMap_isTwoCartesian Z Y f a
  have hsqB : IsTwoCartesian (b.toQuotient qZ).left pb.left F (bY.toQuotient qY).left :=
    mixedQuotientMap_isTwoCartesian Z Y f b
  obtain ⟨ca, hca⟩ := hsqA.exists_lift_isEquivalence
  obtain ⟨cb, hcb⟩ := hsqB.exists_lift_isEquivalence
  obtain ⟨L, sF, sF', cF, cX, h1, h2, h3⟩ :=
    exists_commonMixedMap (a.toQuotient qZ) (b.toQuotient qZ) (aY.toQuotient qY)
      (bY.toQuotient qY) F pa pb ca cb hca hcb
  have hA : IsTwoCartesian L.left (a.commonFst b qZ).left (aY.commonFst bY qY).left
      pa.left := by
    have h0 : IsTwoCartesian (a.commonFst b qZ).left L.left pa.left
        (aY.commonFst bY qY).left :=
      isTwoCartesian_of_lift_isEquivalence (a.commonFst b qZ).left L.left pa.left
        (aY.commonFst bY qY).left sF h1
    exact isTwoCartesian_swap h0
  have hB : IsTwoCartesian L.left (a.commonSnd b qZ).left (aY.commonSnd bY qY).left
      pb.left := by
    have h0 : IsTwoCartesian (a.commonSnd b qZ).left L.left pb.left
        (aY.commonSnd bY qY).left :=
      isTwoCartesian_of_lift_isEquivalence (a.commonSnd b qZ).left L.left pb.left
        (aY.commonSnd bY qY).left sF' h2
    exact isTwoCartesian_swap h0
  have hpa : IsProperMorphismDMStacks ((Z.comparisons i).mixedDM a)
      ((Y.comparisons i).mixedDM aY) pa :=
    isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
      a.classifying Y.stack Y.action f Z.isDM Y.isDM ((Z.comparisons i).mixedDM a)
      ((Y.comparisons i).mixedDM aY) hf
  have hclosed := ((IsProperMorphismDMStacks.iff_stackPointsMap
    ((Z.comparisons i).mixedDM a) ((Y.comparisons i).mixedDM aY) pa).1 hpa).2.2.2
  let s₀ := Pseudofunctor.StrongTrans.id (((aY.mixed qY).X).toSchPseudofunctor)
  have h₁ : IsTwoCartesian
      (Pseudofunctor.StrongTrans.id (((a.mixed qZ).X).toSchPseudofunctor)) pa.left pa.left
      s₀ := by
    have h := @isTwoCartesian_id_comp_equiv _ _ pa.left s₀ (fun a_1 => by
      change (𝟭 _).IsEquivalence
      infer_instance)
    have h' := isTwoCartesian_swap h
    have h'' := isTwoCartesian_of_iso_bottom (ρ_ pa.left) h'
    exact isTwoCartesian_swap h''
  have hlift : ∀ (U : Scheme.{u}) (b : ((aY.mixed qY).X).toSchPseudofunctor.obj ⟨op U⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ U), Flat g ∧ LocallyOfFinitePresentation g ∧
        Surjective g ∧
        ∃ y : ((aY.mixed qY).X).toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((s₀.app ⟨op W⟩).toFunctor.obj y ≅
            (((aY.mixed qY).X).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj b) := by
    intro U b
    refine ⟨U, 𝟙 U, inferInstance, inferInstance, inferInstance,
      (((aY.mixed qY).X).toSchPseudofunctor.map (𝟙 U).op.toLoc).toFunctor.obj b, ⟨?_⟩⟩
    change (𝟭 _).obj _ ≅ _
    exact Iso.refl _
  exact ⟨L, hA, hB, IsProperMorphismDMStacks.of_isClosedMap
    ((Z.comparisons i).comparisonDM a b) ((Y.comparisons i).comparisonDM aY bY) L
    (fun U t => isClosedMap_stackPointsMap_snd_of_locallyLiftable h₁ hlift hA hclosed U t)⟩


/-- Proper pushforward commutes with renaming of the degree. -/
private theorem chowProperPushforward_reindex_degree {X Y : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsProperMorphismDMStacks hX hY f) {m n : ℤ} (e : m = n) (x : rationalChowGroup X.X m) :
    chowProperPushforward k n hX hY f hf (rationalChowReindex e x) =
      rationalChowReindex e (chowProperPushforward k m hX hY f hf x) := by
  subst e
  rw [rationalChowReindex_self, rationalChowReindex_self]

/-- Given a common comparison map that is 2-Cartesian over the first mixed proper maps, flat
pullback along the first common projection commutes with proper pushforward, at the stable
degrees. -/
theorem commonComparison_fst_baseChange (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ)
    (a b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (ha : Y.toStackOver.chowDimension - i < (a.codim : ℤ))
    (hb : Y.toStackOver.chowDimension - i < (b.codim : ℤ))
    (L : StackOver.Hom (a.common b (stackActionQuotientForget Tgrp Z.stack Z.action))
      ((⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension).common
        (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
        (stackActionQuotientForget Tgrp Y.stack Y.action)))
    (hcartA : IsTwoCartesian L.left
      (a.commonFst b (stackActionQuotientForget Tgrp Z.stack Z.action)).left
      ((⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension).commonFst
        (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
        (stackActionQuotientForget Tgrp Y.stack Y.action)).left
      (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
        Y.stack Y.action f).left)
    (hproper : IsProperMorphismDMStacks
      ((Z.comparisons i).comparisonDM a b)
      ((Y.comparisons i).comparisonDM
        (⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
        (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)) L) :
    let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
    let qY := stackActionQuotientForget Tgrp Y.stack Y.action
    let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      (⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    let bY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    let pa : StackOver.Hom (a.mixed qZ) (aY.mixed qY) :=
      stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
        Y.stack Y.action f
    let pushA := chowProperPushforward k (i + a.pair.dimension - r)
      ((Z.comparisons i).mixedDM a) ((Y.comparisons i).mixedDM aY) pa
      ((equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
        Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.1
          ((Z.comparisons i).mixedDM a) ((Y.comparisons i).mixedDM aY) hf)
    let pushAB := chowProperPushforward k
      (i + a.pair.dimension - r + b.pair.dimension)
      ((Z.comparisons i).comparisonDM a b) ((Y.comparisons i).comparisonDM aY bY) L hproper
    ∀ z : rationalChowGroup (a.mixed qZ).X (i + a.pair.dimension - r),
      (Y.comparisons i).fstPullback aY bY (pushA z) =
        pushAB ((Z.comparisons i).fstPullback a b z) := by
  intro qZ qY aY bY pa pushA pushAB z
  have key := openImmersionPushforward_baseChange (aY.mixed qY) (aY.common bY qY) (a.mixed qZ)
    (a.common b qZ) ((Y.comparisons i).mixedDM aY) ((Y.comparisons i).comparisonDM aY bY)
    ((Z.comparisons i).mixedDM a) ((Z.comparisons i).comparisonDM a b)
    (aY.commonFst bY qY) pa L (a.commonFst b qZ) b.pair.dimension
    ((Y.comparisons i).fstFlat aY bY) ((Y.comparisons i).fstDim aY bY)
    ((equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
        Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.1
          ((Z.comparisons i).mixedDM a) ((Y.comparisons i).mixedDM aY) hf) hproper
    ((Z.comparisons i).fstFlat a b) ((Z.comparisons i).fstDim a b)
    (isTwoCartesian_swap hcartA) (i + a.pair.dimension - r) _ rfl z
  have e₁ := LinearMap.congr_fun (EdidinGrahamChowComparisons.fstPullback_def (Y.comparisons i) aY bY)
    (pushA z)
  have e₂ := LinearMap.congr_fun (EdidinGrahamChowComparisons.fstPullback_def (Z.comparisons i) a b) z
  exact e₁.trans (key.trans (congrArg pushAB e₂.symm))

/-- Given a common comparison map that is 2-Cartesian over the second mixed proper maps, flat
pullback along the second common projection commutes with proper pushforward, at the stable
degrees. -/
theorem commonComparison_snd_baseChange (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ)
    (a b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (ha : Y.toStackOver.chowDimension - i < (a.codim : ℤ))
    (hb : Y.toStackOver.chowDimension - i < (b.codim : ℤ))
    (L : StackOver.Hom (a.common b (stackActionQuotientForget Tgrp Z.stack Z.action))
      ((⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension).common
        (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
        (stackActionQuotientForget Tgrp Y.stack Y.action)))
    (hcartB : IsTwoCartesian L.left
      (a.commonSnd b (stackActionQuotientForget Tgrp Z.stack Z.action)).left
      ((⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension).commonSnd
        (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
        (stackActionQuotientForget Tgrp Y.stack Y.action)).left
      (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action b.classifying
        Y.stack Y.action f).left)
    (hproper : IsProperMorphismDMStacks
      ((Z.comparisons i).comparisonDM a b)
      ((Y.comparisons i).comparisonDM
        (⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
        (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)) L) :
    let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
    let qY := stackActionQuotientForget Tgrp Y.stack Y.action
    let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      (⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    let bY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      (⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    let pb : StackOver.Hom (b.mixed qZ) (bY.mixed qY) :=
      stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action b.classifying
        Y.stack Y.action f
    let pushB := chowProperPushforward k (i + b.pair.dimension - r)
      ((Z.comparisons i).mixedDM b) ((Y.comparisons i).mixedDM bY) pb
      ((equivariantChow_mixedFunctoriality b.pair b.classifying b.classifies
        Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.1
          ((Z.comparisons i).mixedDM b) ((Y.comparisons i).mixedDM bY) hf)
    let pushAB := chowProperPushforward k
      (i + a.pair.dimension - r + b.pair.dimension)
      ((Z.comparisons i).comparisonDM a b) ((Y.comparisons i).comparisonDM aY bY) L hproper
    ∀ z : rationalChowGroup (b.mixed qZ).X (i + b.pair.dimension - r),
      (Y.comparisons i).sndPullback aY bY (pushB z) =
        pushAB ((Z.comparisons i).sndPullback a b z) := by
  intro qZ qY aY bY pb pushB pushAB z
  have key := openImmersionPushforward_baseChange (bY.mixed qY) (aY.common bY qY) (b.mixed qZ)
    (a.common b qZ) ((Y.comparisons i).mixedDM bY) ((Y.comparisons i).comparisonDM aY bY)
    ((Z.comparisons i).mixedDM b) ((Z.comparisons i).comparisonDM a b)
    (aY.commonSnd bY qY) pb L (a.commonSnd b qZ) a.pair.dimension
    ((Y.comparisons i).sndFlat aY bY) ((Y.comparisons i).sndDim aY bY)
    ((equivariantChow_mixedFunctoriality b.pair b.classifying b.classifies
        Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.1
          ((Z.comparisons i).mixedDM b) ((Y.comparisons i).mixedDM bY) hf) hproper
    ((Z.comparisons i).sndFlat a b) ((Z.comparisons i).sndDim a b)
    (isTwoCartesian_swap hcartB) (i + b.pair.dimension - r) _ rfl z
  have hdeg : i + (b.pair.dimension : ℤ) - r + (a.pair.dimension : ℤ) =
      i + a.pair.dimension - r + b.pair.dimension := by ring
  have e₁ := LinearMap.congr_fun (EdidinGrahamChowComparisons.sndPullback_def (Y.comparisons i) aY bY)
    (pushB z)
  have e₂ := LinearMap.congr_fun (EdidinGrahamChowComparisons.sndPullback_def (Z.comparisons i) a b) z
  exact e₁.trans ((congrArg (rationalChowReindex hdeg) key).trans
    ((chowProperPushforward_reindex_degree _ _ L hproper hdeg _).symm.trans
      (congrArg pushAB e₂.symm)))

end HodgeAtoms.Stack


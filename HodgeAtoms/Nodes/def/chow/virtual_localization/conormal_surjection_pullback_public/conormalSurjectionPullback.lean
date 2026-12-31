module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.total_finite
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.embedding_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.pairIndependence
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))



/-- A normal cone embedding of the mixed map of `i` at the good pair `a`, in the mixed
pullback of `N` with rank `s`, is the one given by `q` if it is induced by `q` for the square
over the map of action quotients. -/
def IsMixedConeEmbedding {F X : AffineEquivariantDMStack k r}
    {i : F.action.action ⟶ X.action.action}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    {s : ℕ} {v : ℤ} (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N)) : Prop :=
  G.IsInducedBy (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
    (by
      let S := Spec (CommRingCat.of k)
      let T : Grp (Over S) := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
      let presX := stackActionQuotientSlicePresentation T F.stack F.action
      let presY := stackActionQuotientSlicePresentation T X.stack X.action
      have hP := stackActionQuotient_isStack T F.stack F.action
        presX.1 presX.2.val presX.2.property
      have hQ := stackActionQuotient_isStack T X.stack X.action
        presY.1 presY.2.val presY.2.property
      have groupoid : ∀ U : (Over S)ᵒᵖ,
          IsGroupoid ((quotientSlice T.X (Over.mk (𝟙 S))).obj ⟨U⟩) :=
        fun U => by
          change IsGroupoid (QuotientStackObj T.X (Over.mk (𝟙 S)) U.unop)
          infer_instance
      have cell := StackOver.twoFibreProductBaseChangeOfSliceCell hP.1 hQ.1 groupoid hP.2 hQ.2
        (quotientSlice_isStack T.X (Over.mk (𝟙 S)))
        (stackActionQuotientSliceMap T F.stack X.stack F.action X.action i)
        (stackActionQuotientSliceForget T X.stack X.action)
        (stackActionQuotientSliceForget T F.stack F.action)
        (stackActionQuotientSliceForgetComparison T F.stack X.stack F.action X.action i)
        (stackActionQuotientSliceForgetComparison_base T F.stack X.stack F.action X.action i)
        a.classifying
      exact cell) q

/-- For an equivariant closed immersion `i : F ⟶ X` and a surjection `q` from the dual of a
module `N` of rank `s` on `[F/T]` to the conormal sheaf of `[F/T] ⟶ [X/T]`, the mixed map of
`i` at every good pair has a normal cone embedding induced by `q`. -/
@[blueprint "mixed_cone_embedding_exists"]
theorem exists_isMixedConeEmbedding {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    ∃ G, IsMixedConeEmbedding q (s := s) a stable G := by
  have hZ := X.comparisons v |>.mixedDM a
  have hW := (F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)
  let w := stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i
  have hw : IsClosedImmersion w.left := isClosedImmersion_mixedQuotientMap F X i hi a
  obtain ⟨D⟩ := stackDeformationSpace_nonempty w hw hZ.1
  have hD : IsSeparatedDMFiniteType D.total := isSeparatedDMFiniteType_deformationTotal w hZ D
  have hprod := exists_isTwoCartesian_openPart w hZ D
  obtain ⟨b, -, hb⟩ := id hprod
  have hflat := openProjection_flat_pureRelativeDimension D b hb
  exact exists_normalConeEmbedding_isInducedBy hW hZ.1 _
    (mixedQuotientMap_isTwoCartesian F X i a) hw
    (a.toQuotient_isRepresentableWith_smooth (stackActionQuotientForget Tgrp X.stack X.action))
    s N hN q D hD (isFlatMorphismDMStacks_deformationParameter w hZ D) hprod hflat.1 hflat.2
    (isSeparatedDMFiniteType_closedSubstack D.total hD D.zero)

/-- Embeddings induced by `q` at two good pairs give the same operation: the chosen cells are
2-Cartesian, so pair independence applies. -/
private theorem movingPullbackAtMixedPair_eq_of_isMixedConeEmbedding_two_pairs
    {F X : AffineEquivariantDMStack k r} {i : F.action.action ⟶ X.action.action}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) {s : ℕ}
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (hf : IsClosedImmersion (equivariantQuotientMap F X i))
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a a' : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (stable' : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a'.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (G' : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a'.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a' stable')) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a' stable').toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (hG : IsMixedConeEmbedding q (s := s) a stable G)
    (hG' : IsMixedConeEmbedding q (s := s) a' stable' G') :
    movingPullbackAtMixedPair F X i N s v hX hF a stable G =
      movingPullbackAtMixedPair F X i N s v hX hF a' stable' G' := by
  let S := Spec (CommRingCat.of k)
  let T : Grp (Over S) := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  let presX := stackActionQuotientSlicePresentation T F.stack F.action
  let presY := stackActionQuotientSlicePresentation T X.stack X.action
  have hP := stackActionQuotient_isStack T F.stack F.action
    presX.1 presX.2.val presX.2.property
  have hQ := stackActionQuotient_isStack T X.stack X.action
    presY.1 presY.2.val presY.2.property
  have groupoid : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((quotientSlice T.X (Over.mk (𝟙 S))).obj ⟨U⟩) :=
    fun U => by
      change IsGroupoid (QuotientStackObj T.X (Over.mk (𝟙 S)) U.unop)
      infer_instance
  have cart := fun a₀ : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension =>
    StackOver.twoFibreProductBaseChangeOfSliceCell_lift_isEquivalence hP.1 hQ.1 groupoid
      hP.2 hQ.2 (quotientSlice_isStack T.X (Over.mk (𝟙 S)))
      (stackActionQuotientSliceMap T F.stack X.stack F.action X.action i)
      (stackActionQuotientSliceForget T X.stack X.action)
      (stackActionQuotientSliceForget T F.stack F.action)
      (stackActionQuotientSliceForgetComparison T F.stack X.stack F.action X.action i)
      (stackActionQuotientSliceForgetComparison_base T F.stack X.stack F.action X.action i)
      a₀.classifying
  exact movingPullbackAtMixedPair_pair_indep i q s hN hf v hX hF a a' stable stable' G G'
    _ (cart a) hG _ (cart a') hG'

/-- Any two normal cone embeddings induced by `q` at a good pair `a` give the same operation
`A_v^T(X) ⟶ A_{v-s}^T(F)`. -/
@[blueprint "moving_pullback_at_mixed_pair_induced_unique"]
theorem movingPullbackAtMixedPair_eq_of_isMixedConeEmbedding {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G G' : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (hG : IsMixedConeEmbedding q (s := s) a stable G)
    (hG' : IsMixedConeEmbedding q (s := s) a stable G') :
    movingPullbackAtMixedPair F X i N s v hX hF a stable G =
      movingPullbackAtMixedPair F X i N s v hX hF a stable G' :=
  movingPullbackAtMixedPair_eq_of_isMixedConeEmbedding_two_pairs
    q hN (isClosedImmersion_equivariantQuotientMap i hi) v hX hF a a stable stable G G' hG hG'

/-- Exactly one linear map is the operation at `a` for every normal cone embedding induced
by `q`. -/
private theorem existsUnique_conormalSurjectionPullbackAt {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    ∃! f : EquivariantChowGroup X v →ₗ[ℚ] EquivariantChowGroup F (v - (s : ℤ)),
      ∀ G, IsMixedConeEmbedding q (s := s) a stable G →
        f = movingPullbackAtMixedPair F X i N s v hX hF a stable G := by
  obtain ⟨G, hG⟩ := exists_isMixedConeEmbedding i hi q s hN v a stable
  exact ⟨_, fun G' hG' => movingPullbackAtMixedPair_eq_of_isMixedConeEmbedding
    i hi q s hN v hX hF a stable G G' hG hG', fun f hf => hf G hG⟩

/-- The pullback of degree `-s` given by `q` at a good pair `a`: the operation at `a` for
any normal cone embedding induced by `q`. -/
def conormalSurjectionPullbackAt {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    EquivariantChowGroup X v →ₗ[ℚ] EquivariantChowGroup F (v - (s : ℤ)) :=
  (existsUnique_conormalSurjectionPullbackAt i hi q s hN v hX hF a stable).choose

/-- The pullback at `a` is the operation for every normal cone embedding induced by `q`. -/
@[blueprint "conormal_surjection_pullback_at_eq"]
theorem conormalSurjectionPullbackAt_eq {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (hG : IsMixedConeEmbedding q (s := s) a stable G) :
    conormalSurjectionPullbackAt i hi q s hN v hX hF a stable =
      movingPullbackAtMixedPair F X i N s v hX hF a stable G :=
  (existsUnique_conormalSurjectionPullbackAt i hi q s hN v hX hF a stable).choose_spec.1 G hG

/-- Let `i : F ⟶ X` be an equivariant closed immersion of separated finite-type
Deligne–Mumford stacks with split-torus action, `N` a finite locally free module of rank `s` on
`[F/T]` and `q` a surjection from the dual of `N` to the conormal sheaf of `[F/T] ⟶ [X/T]`.
The pullback `A_v^T(X) ⟶ A_{v-s}^T(F)`: evaluate at a good pair, specialize to the normal cone
of the mixed map, push forward along its embedding in the mixed bundle of `N` given by `q`,
apply the inverse of flat pullback along the bundle, and apply the inverse of evaluation.
It is zero when `X` or `F` is empty. -/
@[blueprint "conormal_surjection_pullback"]
def conormalSurjectionPullback {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) :
    EquivariantChowGroup X v →ₗ[ℚ] EquivariantChowGroup F (v - (s : ℤ)) := by
  classical
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  · by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
    · let inputBound := X.toStackOver.chowDimension - v
      let outputBound := F.toStackOver.chowDimension - (v - (s : ℤ))
      let c : ℕ := (max inputBound outputBound + 1).toNat
      have hcX : inputBound < (c : ℤ) := by omega
      have hcF : outputBound < (c : ℤ) := by omega
      let a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
        mkStandardStablePair v X.toStackOver.chowDimension c hcX
      exact conormalSurjectionPullbackAt i hi q s hN v hX hF a hcF
    · exact 0
  · exact 0

/-- The pullback is the operation at every good pair in the stable range, for every normal
cone embedding induced by `q`. -/
@[blueprint "conormal_surjection_pullback_at_any_pair"]
theorem conormalSurjectionPullback_eq_at {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    ∀ G, IsMixedConeEmbedding q (s := s) a stable G →
      conormalSurjectionPullback i hi q s hN v =
        movingPullbackAtMixedPair F X i N s v hX hF a stable G := by
  intro G hG
  -- The standard pair used in the definition of `conormalSurjectionPullback`.
  let inputBound := X.toStackOver.chowDimension - v
  let outputBound := F.toStackOver.chowDimension - (v - (s : ℤ))
  let c : ℕ := (max inputBound outputBound + 1).toNat
  have hcX : inputBound < (c : ℤ) := by omega
  have hcF : outputBound < (c : ℤ) := by omega
  let a0 : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
    mkStandardStablePair v X.toStackOver.chowDimension c hcX
  have hdef : conormalSurjectionPullback i hi q s hN v =
      conormalSurjectionPullbackAt i hi q s hN v hX hF a0 hcF := by
    unfold conormalSurjectionPullback
    rw [dif_pos hX, dif_pos hF]
  obtain ⟨G0, hG0⟩ := exists_isMixedConeEmbedding i hi q s hN v a0 hcF
  rw [hdef, conormalSurjectionPullbackAt_eq i hi q s hN v hX hF a0 hcF G0 hG0]
  exact movingPullbackAtMixedPair_eq_of_isMixedConeEmbedding_two_pairs
    q hN (isClosedImmersion_equivariantQuotientMap i hi) v hX hF a0 a hcF stable G0 G hG0 hG

end HodgeAtoms.Stack

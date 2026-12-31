module

public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift_evaluation
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The ordinary-to-equivariant Chow lift for the trivial action of the split torus is
independent of the supplied descent of the identity cocone. -/
theorem trivialEquivariantChowLift_independent
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} {desc' : _}
    (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (hdesc' : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc')
    (v : ℤ) (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X v) :
    trivialEquivariantChowLift r F hF hdesc v x =
      trivialEquivariantChowLift r F hF hdesc' v x := by
  classical
  have whiskerIso : ∀ {A B C : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
      (g : A ⟶ B) {p q : B ⟶ C}
      (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := B) (G := C)) p q),
      @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := C)) (g ≫ p) (g ≫ q) := by
    intro A B C g p q e
    exact Bicategory.whiskerLeftIso g e
  apply Subtype.ext
  funext a
  rw [trivialEquivariantChowLift_evaluation r F hF hdesc v a x,
    trivialEquivariantChowLift_evaluation r F hF hdesc' v a x]
  let M : AffineEquivariantDMStack k r :=
    ⟨F, trivialCoherentAction (yonedaGrp.obj Tgrp) F.val, hF⟩
  let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
  have hX : IsSeparatedDMFiniteType (a.mixed q) := (M.comparisons v).mixedDM a
  by_cases hd : r ≤ a.pair.dimension
  · have hflat1 : IsFlatMorphismDMStacks
        (trivialActionMixedProjection r F hdesc a).left :=
      (trivialActionMixedStageProjection r F hF hdesc a).2.1
    have hflat2 : IsFlatMorphismDMStacks
        (trivialActionMixedProjection r F hdesc' a).left :=
      (trivialActionMixedStageProjection r F hF hdesc' a).2.1
    have hdim1 : IsPureRelativeDimensionDMStacks
        (trivialActionMixedProjection r F hdesc a).left (a.pair.dimension - r) :=
      (trivialActionMixedStageProjection r F hF hdesc a).2.2.1
    have hdim2 : IsPureRelativeDimensionDMStacks
        (trivialActionMixedProjection r F hdesc' a).left (a.pair.dimension - r) :=
      (trivialActionMixedStageProjection r F hF hdesc' a).2.2.1
    have cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (a.mixed q).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor))
        (trivialActionMixedProjection r F hdesc a).left
        (trivialActionMixedProjection r F hdesc' a).left := by
      classical
      rw [trivialActionMixedProjection_left r F hdesc a,
        trivialActionMixedProjection_left r F hdesc' a]
      exact whiskerIso (a.toQuotient q).left
        (Classical.choice (trivialActionQuotientProjection_unique Tgrp F hdesc hdesc'))
    have hfp := dmFlatPullbackIsoInvariance (k := k) hX hF
      (trivialActionMixedProjection r F hdesc a)
      (trivialActionMixedProjection r F hdesc' a)
      cell hflat1 hflat2 (a.pair.dimension - r) hdim1 hdim2 v
    have h1 : trivialMixedStageChowPullback r F hF hdesc v a x =
        rationalChowReindex (show v + ((a.pair.dimension - r : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) by rw [Nat.cast_sub hd]; ring)
          (rationalChowFlatPullback hX hF (trivialActionMixedProjection r F hdesc a)
            hflat1 (a.pair.dimension - r) hdim1 v x) := by
      unfold trivialMixedStageChowPullback
      rw [dite_eq_left hd]
      rfl
    have h2 : trivialMixedStageChowPullback r F hF hdesc' v a x =
        rationalChowReindex (show v + ((a.pair.dimension - r : ℕ) : ℤ) =
            v + (a.pair.dimension : ℤ) - (r : ℤ) by rw [Nat.cast_sub hd]; ring)
          (rationalChowFlatPullback hX hF (trivialActionMixedProjection r F hdesc' a)
            hflat2 (a.pair.dimension - r) hdim2 v x) := by
      unfold trivialMixedStageChowPullback
      rw [dite_eq_left hd]
      rfl
    rw [h1, h2, hfp]
  · have h1 : trivialMixedStageChowPullback r F hF hdesc v a x = 0 := by
      unfold trivialMixedStageChowPullback
      rw [dite_eq_right hd]
      rfl
    have h2 : trivialMixedStageChowPullback r F hF hdesc' v a x = 0 := by
      unfold trivialMixedStageChowPullback
      rw [dite_eq_right hd]
      rfl
    rw [h1, h2]

end HodgeAtoms.Stack

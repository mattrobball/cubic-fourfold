module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.nonpositive_push
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "qMap" Z:max => stackActionQuotientForget T (Z).stack (Z).action

/-- A mixed space over the quotient of a stack without geometric points has no points. -/
theorem isEmpty_mixed_of_no_points (F : AffineEquivariantDMStack k r)
    (hF : ¬ Nonempty (GeometricPoint F.toStackOver.X))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    IsEmpty (StackPoints (a.mixed (qMap F)).X) := by
  have := splitTorus_smooth (k := k) r
  obtain ⟨p, t, sq, ht⟩ := stackActionQuotient_unit_isTwoCartesian T F.stack F.action
  have surj := (stackActionQuotient_unit_points_continuous_open_surjective T F.stack F.action
    F.isDM.1 p t sq ht).2.2
  refine ⟨fun x => ?_⟩
  obtain ⟨y, _⟩ := surj (stackPointsMap (a.toQuotient (qMap F)).left x)
  exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint F.toStackOver.X hF).false y

/-- Surjectivity in a degree follows from vanishing in that degree off the closed image. -/
theorem chowProperPushforward_surjective_of_open_complement {X Y : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY f)
    (hc : IsClosedImmersion f.left) (j : ℤ)
    (hv : ∀ Z : ClosedSubstack Y.X,
      (∀ (U : Scheme.{u}) (z : Y.X.toSchPseudofunctor.obj ⟨op U⟩),
        Z.objects.prop ⟨op U⟩ z ↔ ∃ y : X.X.toSchPseudofunctor.obj ⟨op U⟩,
          Nonempty ((f.left.app ⟨op U⟩).toFunctor.obj y ≅ z)) →
      Subsingleton (rationalChowGroup (Z.openComplement Y).1.X j)) :
    Function.Surjective (chowProperPushforward k j hX hY f hp) := by
  obtain ⟨Z, e, he, eq, hZ⟩ := closedSubstack_of_stackClosedImmersion f hc
  obtain ⟨hz, _, hi, _, _, _, loc⟩ := chowLocalizationSequence Y Z hY
  obtain ⟨_, _, _, hex, _⟩ := loc j
  have pe := (equiv_isProper_flat_pureDimensionZero hX hz e he).1
  rw [chowProperPushforward_comp_eq_of_iso hX hz hY e (Z.inclusionOver Y) f pe hi hp
    ⟨eqToIso (congrArg Over.Hom.left eq)⟩ j]
  intro x
  obtain ⟨y, hy⟩ := (hex x).mp ((hv Z hZ).elim _ _)
  obtain ⟨w, hw⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hX hz e he j).2 y
  exact ⟨w, by rw [LinearMap.comp_apply, hw]; exact hy⟩

/-- It suffices to kill the Chow group of the open complement at a single stable
mixed pair in each nonpositive degree. The source is allowed to be empty. -/
theorem localizedChow_surjective_of_mixed_complement [NeZero r]
    (M F : AffineEquivariantDMStack k r) (i : F.action.action ⟶ M.action.action)
    (hi : IsProperMorphismDMStacks F.isDM M.isDM
      (coherentActionUnderlyingMap T F.stack F.action M.stack M.action i))
    (hc : IsClosedImmersion (coherentActionUnderlyingMap T F.stack F.action M.stack M.action i).left)
    (hv : Nonempty (GeometricPoint M.toStackOver.X) → ∀ j : ℤ, j ≤ 0 →
      ∃ a : EdidinGrahamStablePair (K := k) r j F.toStackOver.chowDimension,
        M.toStackOver.chowDimension - j < a.codim ∧
        let X := a.mixed (qMap F)
        let Y := a.mixed (qMap M)
        let f := stackActionMixedQuotientMapAlong T F.stack F.action a.classifying M.stack M.action i
        ∀ Z : ClosedSubstack Y.X,
          (∀ (U : Scheme.{u}) (z : Y.X.toSchPseudofunctor.obj ⟨op U⟩),
            Z.objects.prop ⟨op U⟩ z ↔ ∃ y : X.X.toSchPseudofunctor.obj ⟨op U⟩,
              Nonempty ((f.left.app ⟨op U⟩).toFunctor.obj y ≅ z)) →
          Subsingleton (rationalChowGroup (Z.openComplement Y).1.X (j + a.pair.dimension - r))) :
    Function.Surjective (localizedEquivariantChowPushforward F M i hi) := by
  apply localizedChow_concentration_surjective_of_nonpos M F i hi
  intro j hj x
  by_cases hM : Nonempty (GeometricPoint M.toStackOver.X)
  · obtain ⟨a, ha, hv⟩ := hv hM j hj
    let b : EdidinGrahamStablePair (K := k) r j M.toStackOver.chowDimension :=
      ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    obtain ⟨hX, hY, _, hproper, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
      a.classifies F.stack M.stack F.action M.action F.isDM M.isDM i
    have hp := hproper hX hY hi
    have surj := chowProperPushforward_surjective_of_open_complement hX hY _ hp
      (isClosedImmersion_mixedQuotientMap F M i hc a) (j + a.pair.dimension - r) hv
    obtain ⟨y, hy⟩ := surj (equivariantChowEval M j hM b x)
    by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
    · obtain ⟨w, hw⟩ := (equivariantChowEval F j hF a).surjective y
      refine ⟨w, (equivariantChowEval M j hM b).injective ?_⟩
      rw [equivariantChowPushforward_atAnyStablePair F M i hi j hF hM a ha]
      exact (equivariantChowPushforwardAtStablePair_eval F M i hi j hF hM a ha hX hY hp w).trans
        (hw.symm ▸ hy)
    · have := isEmpty_mixed_of_no_points F hF a
      have hzero := rationalChowGroup_subsingleton_of_isEmpty (a.mixed (qMap F)).X
        (j + a.pair.dimension - r)
      refine ⟨0, (equivariantChowEval M j hM b).injective ?_⟩
      rw [map_zero, map_zero, ← hy, hzero.elim y 0]
      exact (map_zero _).symm
  · exact ⟨0, (equivariantChowGroup_subsingleton M j hM).elim _ _⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.InvariantSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Restriction
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EtaleLocalizationStabilizerMembership
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.GroupoidScheme

namespace HodgeAtoms.Stack

universe u

/-- Restriction to a reduced invariant closed subscheme pulls back the smooth source map. -/
theorem isPullback_restrictionSource_of_closed_invariant {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) [IsClosedImmersion g.left] [IsReduced U'.left]
    [Smooth G.source.left] (hg : IsInvariantSet G (Set.range g.left.base)) :
    IsPullback (restrictionArrowsToArrows G g) (restrictionSource G g) G.source g := by
  have : Mono g := Over.mono_of_mono_left g
  let P := pullback G.source g
  let x : P ⟶ G.arrows := pullback.fst G.source g
  let y : P ⟶ U' := pullback.snd G.source g
  have hxy : x ≫ G.source = y ≫ g := pullback.condition
  -- Work on the universal cone, since a general test scheme need not be reduced.
  have hpb : IsPullback x.left y.left G.source.left g.left :=
    IsPullback.map (Over.forget S) (IsPullback.of_hasPullback G.source g)
  have : Smooth y.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hpb inferInstance
  have : IsReduced P.left := Stacks.AlgebraicGeometry.isReduced_of_smooth y.left
  have hrange : Set.range (x ≫ G.target).left.base ⊆ Set.range g.left.base := by
    rintro w ⟨τ, rfl⟩
    have hs : G.source.left.base (x.left.base τ) ∈ Set.range g.left.base := by
      refine ⟨y.left.base τ, ?_⟩
      have h := congrArg (fun k : P ⟶ G.objects => k.left.base τ) hxy
      simpa [Over.comp_left, Scheme.Hom.comp_apply] using h.symm
    simpa [Over.comp_left, Scheme.Hom.comp_apply] using hg (x.left.base τ) hs
  obtain ⟨l, hl⟩ := Stacks.AlgebraicGeometry.exists_lift_of_immersion_of_isReduced
    g.left (x ≫ G.target).left hrange
  have hw : l ≫ U'.hom = P.hom := by
    rw [← Over.w g, ← Category.assoc, hl]
    exact Over.w (x ≫ G.target)
  let z : P ⟶ U' := Over.homMk l hw
  have hz : z ≫ g = x ≫ G.target := Over.OverMorphism.ext hl
  have hj : pullback.lift z x hz ≫ pullback.snd g G.target =
      𝟙 P ≫ pullback.fst G.source g := by
    rw [pullback.lift_snd, Category.id_comp]
  let j : P ⟶ restrictionArrows G g := pullback.lift (pullback.lift z x hz) (𝟙 P) hj
  have ja : j ≫ restrictionArrowsToArrows G g = x :=
    (pullback.lift_fst_assoc _ _ hj (pullback.snd g G.target)).trans
      (pullback.lift_snd z x hz)
  have js : j ≫ restrictionSource G g = y :=
    (pullback.lift_snd_assoc _ _ hj (pullback.snd G.source g)).trans (Category.id_comp y)
  let lift (s : PullbackCone G.source g) := pullback.lift s.fst s.snd s.condition ≫ j
  have ha (s : PullbackCone G.source g) : lift s ≫ restrictionArrowsToArrows G g = s.fst := by
    unfold lift
    rw [Category.assoc, ja]
    exact pullback.lift_fst _ _ _
  have hs (s : PullbackCone G.source g) : lift s ≫ restrictionSource G g = s.snd := by
    unfold lift
    rw [Category.assoc, js]
    exact pullback.lift_snd _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (restriction_condition G g).symm
    lift ha hs (fun s m hm₁ hm₂ => ?_))
  have he := hm₁.trans (ha s).symm
  refine restriction_hom_ext G g m (lift s) (hm₂.trans (hs s).symm) ?_ he
  apply (cancel_mono g).mp
  rw [Category.assoc, Category.assoc, ← restriction_condition', ← Category.assoc, he,
    Category.assoc]

end HodgeAtoms.Stack

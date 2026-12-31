module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.vector_bundle_smooth_of_dimension
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isOpen_of_same_dimension
import HodgeAtoms.Nodes.Concepts.vector_bundle_points_fibres_preconnected
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- In the smooth expected-dimensional case the pulled-back cone is the whole presenting bundle. -/
@[blueprint "bf_smooth_expected_full_cone"]
theorem behrendFantechiConeWitness_full_of_smoothExpectedDimension
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (smooth : SmoothAlgebraicStackOfDimension X (b + (r₀ : ℤ) - r₁))
    (witness : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    let G := witness.presentation
    IsIso (ClosedSubstack.inclusionOver G.bundle
      (G.cone.subcone.inverseImage G.quotient.left)).left := by
  dsimp only
  let G := witness.presentation
  let C₁ : ClosedSubstack G.bundle.X := G.cone.subcone.inverseImage G.quotient.left
  -- Step 1: `G.bundle` is smooth over `Spec K` of pure dimension `b + r₀`.
  have hSmoothV₁ :
      SmoothAlgebraicStackOfDimension
        ⟨witness.V₁.total, witness.V₁.proj.vcomp X.toBase⟩ (b + (r₀ : ℤ)) := by
    have h := vectorBundle_smoothAlgebraicStackOfDimension hX.1 smooth witness.M₁ witness.V₁
    rwa [sub_add_cancel] at h
  have hSmoothBundle : SmoothAlgebraicStackOfDimension G.bundle (b + (r₀ : ℤ)) :=
    witness.bundleEq.symm ▸ hSmoothV₁
  -- Step 2: The image of `|C₁|` in `|G.bundle|` is both open and closed.
  have hOpen :
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology G.bundle.X) (Set.range C₁.pointsMap) :=
    smooth_closedSubstack_isOpen_range_pointsMap_of_sameDimension
      hSmoothBundle C₁ witness.coneDimension
  have hClosed :
      @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology G.bundle.X) (Set.range C₁.pointsMap) :=
    ClosedSubstack.pointsMap_isClosed_range C₁
  -- Step 3: Every fibre of `|G.projection| : |G.bundle| → |X|` is preconnected.
  have hTransport :
      ∀ (P : ∀ Y : StackOver (Spec (CommRingCat.of K)), StackOver.Hom Y X → Prop)
        {Y₁ Y₂ : StackOver (Spec (CommRingCat.of K))} (e : Y₁ = Y₂)
        (f₁ : StackOver.Hom Y₁ X) (f₂ : StackOver.Hom Y₂ X),
        e ▸ f₁ = f₂ → P Y₂ f₂ → P Y₁ f₁ := by
    rintro P Y₁ _ rfl f₁ _ rfl h
    exact h
  have hFibres :
      ∀ x : dmFiniteTypeProperStacks.points X.X,
        @_root_.IsPreconnected _ (dmFiniteTypeProperStacks.pointsTopology G.bundle.X)
          ((Classical.choose (points_map_continuous
            (G.projection.left : StackInGroupoids.Hom G.bundle.X X.X))) ⁻¹' {x}) :=
    hTransport
      (fun Y f => ∀ x : dmFiniteTypeProperStacks.points X.X,
        @_root_.IsPreconnected _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
          ((Classical.choose (points_map_continuous
            (f.left : StackInGroupoids.Hom Y.X X.X))) ⁻¹' {x}))
      witness.bundleEq G.projection
      (Over.homMk witness.V₁.proj rfl :
        StackOver.Hom ⟨witness.V₁.total, witness.V₁.proj.vcomp X.toBase⟩ X)
      witness.projectionEq
      (vectorBundle_pointsMap_preimage_isPreconnected hX.1 witness.M₁ witness.V₁)
  -- Step 4: `|C₁| → |G.bundle| → |X|` is surjective, so the clopen range of `C₁.pointsMap` is univ.
  have hSurjBase :
      Function.Surjective
        ((Classical.choose (points_map_continuous
          (G.projection.left : StackInGroupoids.Hom G.bundle.X X.X))) ∘ C₁.pointsMap) :=
    behrendFantechiConeWitness_cone_points_surjective_over_base hX hB p E witness
  have hTop : ∀ {α β γ : Type 1} [TopologicalSpace β] {g : α → β} {f : β → γ},
      IsOpen (Set.range g) → IsClosed (Set.range g) →
      (∀ x : γ, _root_.IsPreconnected (f ⁻¹' {x})) →
      Function.Surjective (f ∘ g) →
      Function.Surjective g := by
    intro α β γ _ g f hO hC hF hS v
    obtain ⟨c, hc⟩ := hS (f v)
    by_contra hv
    have hSub : f ⁻¹' {f v} ⊆ Set.range g ∪ (Set.range g)ᶜ :=
      fun z _ => Classical.em (z ∈ Set.range g)
    have hMeetU : (f ⁻¹' {f v} ∩ Set.range g).Nonempty := ⟨g c, hc, c, rfl⟩
    have hMeetUc : (f ⁻¹' {f v} ∩ (Set.range g)ᶜ).Nonempty := ⟨v, rfl, hv⟩
    obtain ⟨w, _, hwU, hwUc⟩ := hF (f v) _ _ hO hC.isOpen_compl hSub hMeetU hMeetUc
    exact hwUc hwU
  have hSurj : Function.Surjective C₁.pointsMap :=
    @hTop _ _ _ (dmFiniteTypeProperStacks.pointsTopology G.bundle.X)
      C₁.pointsMap
      (Classical.choose (points_map_continuous
        (G.projection.left : StackInGroupoids.Hom G.bundle.X X.X)))
      hOpen hClosed hFibres hSurjBase
  -- Step 5: A closed substack of a smooth stack over `Spec K` surjective on points is an iso.
  exact smooth_closedSubstack_isIso_of_surjective_pointsMap hSmoothBundle.2.1 C₁ hSurj

end HodgeAtoms.Stack

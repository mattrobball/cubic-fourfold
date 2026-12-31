module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.invariant_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.closed_restriction
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.Topology.Noetherian.CounterexampleNoClosedPoint
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteTypePoint
import StacksFrontier.AlgebraicGeometry.GroupScheme.Pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.GroupoidScheme

namespace HodgeAtoms.Stack

universe u v

/-- A nonempty closed subset of the orbit space has a proper closed subset
off which the reduced restriction admits an affine slice with finite surjective saturation. -/
theorem exists_slice_over_closed_quotient
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsNoetherian G.objects.left] [IsNoetherian G.arrows.left]
    [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (stabilizer G).hom]
    {X : Type v} [TopologicalSpace X] (π : G.objects.left → X)
    (hp : Topology.IsQuotientMap π)
    (horbit : ∀ x y, π x = π y ↔ ∃ a, G.source.left a = x ∧ G.target.left a = y)
    (C : TopologicalSpace.Closeds X) (hne : (C : Set X).Nonempty) :
    ∃ (C' : TopologicalSpace.Closeds X), C' < C ∧
      ∃ (H : GroupoidScheme S) (p : H.Hom G),
        IsClosedImmersion p.mapObjects.left ∧ IsReduced H.objects.left ∧
        Set.range p.mapObjects.left = π ⁻¹' (C : Set X) ∧
        IsPullback p.mapArrows H.source G.source p.mapObjects ∧
        ∃ (Z : Scheme.{u}) (g : Z ⟶ H.objects.left) (W : H.objects.left.Opens),
          IsReduced Z ∧ IsAffine Z ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧
          (∀ x, x ∈ W ↔ π (p.mapObjects.left x) ∉ C') ∧
          IsFinite ((pullback.snd g H.target.left ≫ H.source.left) ∣_ W) ∧
          Surjective ((pullback.snd g H.target.left ≫ H.source.left) ∣_ W) := by
  let A : TopologicalSpace.Closeds G.objects.left :=
    ⟨π ⁻¹' (C : Set X), C.isClosed.preimage hp.continuous⟩
  let V : Over S := Over.mk (reducedClosedSubschemeι A ≫ G.objects.hom)
  let j : V ⟶ G.objects := Over.homMk (reducedClosedSubschemeι A)
  have : IsReduced V.left := reducedClosedSubscheme_isReduced A
  have : IsClosedImmersion j.left := reducedClosedSubschemeι_isClosedImmersion A
  have hj : Set.range j.left.base = π ⁻¹' (C : Set X) := range_reducedClosedSubschemeι A
  have hi : IsInvariantSet G (Set.range j.left.base) := by
    rw [hj]
    intro a ha
    change π (G.source.left a) ∈ C at ha
    change π (G.target.left a) ∈ C
    rwa [← (horbit _ _).mpr ⟨a, rfl, rfl⟩]
  let R := GroupoidScheme.restrict G j
  let H := R.groupoid
  let p := R.hom
  let i := p.mapObjects.left
  have hci : IsClosedImmersion i := by
    unfold i p
    rw [R.mapObjects_eq, Over.comp_left, Over.eqToHom_left]
    infer_instance
  have hr : Set.range i = π ⁻¹' (C : Set X) := by
    unfold i p
    rw [R.mapObjects_eq, Over.comp_left, ← hj]
    rw [Over.eqToHom_left]
    exact (eqToHom (congrArg Over.left R.objects_eq)).surjective.range_comp j.left.base
  have pb : IsPullback p.mapArrows H.source G.source p.mapObjects := by
    apply (isPullback_restrictionSource_of_closed_invariant G j hi).of_iso
      (eqToIso R.arrows_eq.symm) (Iso.refl _) (eqToIso R.objects_eq.symm) (Iso.refl _)
    all_goals simp [p, H, R.mapArrows_eq, R.source_eq, R.mapObjects_eq]
  have : Nonempty H.objects.left := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, rfl⟩ := hp.surjective x
    obtain ⟨z, _⟩ := (show y ∈ Set.range i by rw [hr]; exact hx)
    exact ⟨z⟩
  have : IsNoetherian H.objects.left := isNoetherian_of_isClosedImmersion i
  have hred : IsReduced H.objects.left := by rw [show H.objects = V from R.objects_eq]; assumption
  obtain ⟨u, hu⟩ := Stacks.TopologicalSpace.NoetherianSpace.exists_isClosed_singleton H.objects.left
  obtain ⟨Z, g, W, hz, ha, hg, hf, hn, hw, hfin, hs⟩ :=
    exists_reduced_affine_slice_over_invariant_open G j hi u (isFiniteTypePoint_of_isClosed_singleton hu)
  let B := i '' (W : Set H.objects.left)ᶜ
  have sat (x y : H.objects.left) (e : π (i x) = π (i y)) (hx : x ∈ W) : y ∈ W := by
    obtain ⟨a, h₁, h₂⟩ := (horbit _ _).mp e
    obtain ⟨b, hb, hb'⟩ := Scheme.exists_preimage_of_isPullback (pb.map (Over.forget S)) a x h₁
    have hy : H.target.left b = y := by
      apply i.injective
      change (H.target.left ≫ p.mapObjects.left) b = i y
      rw [← p.map_target_left, Scheme.Hom.comp_apply]
      exact (congrArg G.target.left.base hb).trans h₂
    rw [← hy]
    apply hw b
    exact hb'.symm ▸ hx
  have hc : IsClosed (π '' B) := by
    rw [← hp.isClosed_preimage]
    have eq : π ⁻¹' (π '' B) = B := by
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
      rintro y ⟨_, ⟨x, hx, rfl⟩, he⟩
      have hy : y ∈ Set.range i := by
        rw [hr, Set.mem_preimage, ← he]
        exact show i x ∈ π ⁻¹' (C : Set X) from hr ▸ Set.mem_range_self x
      obtain ⟨z, rfl⟩ := hy
      exact ⟨z, fun h => hx (sat z x he.symm h), rfl⟩
    rw [eq]
    exact i.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl
  let C' : TopologicalSpace.Closeds X := ⟨π '' B, hc⟩
  have iffW (x : H.objects.left) : x ∈ W ↔ π (i x) ∉ C' := by
    constructor
    · rintro hx ⟨_, ⟨y, hy, rfl⟩, he⟩
      exact hy (sat x y he.symm hx)
    · exact fun h => Classical.byContradiction fun hx => h ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨C', ⟨?_, ?_⟩, H, p, hci, hred, hr, pb, Z, g, W, hz, ha, hg, hf, iffW, hfin, hs⟩
  · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
    exact show i x ∈ π ⁻¹' (C : Set X) from hr ▸ Set.mem_range_self x
  · obtain ⟨x, hx⟩ := hn
    intro h
    exact (iffW x).mp hx (h (show i x ∈ π ⁻¹' (C : Set X) from hr ▸ Set.mem_range_self x))

end HodgeAtoms.Stack

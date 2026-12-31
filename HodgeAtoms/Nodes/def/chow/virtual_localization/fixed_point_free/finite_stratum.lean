module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.closed_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.target_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.restrict_open_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_cover_over_immersion
import StacksFrontier.AlgebraicGeometry.GroupScheme.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Each nonempty closed orbit subset contains a stratum admitting a reduced slice.
Its arrow scheme gives a finite surjection after every base change into the stratum. -/
theorem exists_slice_finite_on_stratum
    {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsNoetherian G.objects.left] [IsNoetherian G.arrows.left]
    [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (stabilizer G).hom]
    {X : Type v} [TopologicalSpace X] (π : G.objects.left → X)
    (hp : Topology.IsQuotientMap π)
    (horbit : ∀ x y, π x = π y ↔ ∃ a, G.source.left a = x ∧ G.target.left a = y)
    (C : TopologicalSpace.Closeds X) (hne : (C : Set X).Nonempty) :
    ∃ (C' : TopologicalSpace.Closeds X), C' < C ∧
      ∃ (B : Scheme.{u}) (i : B ⟶ G.objects.left), IsReduced B ∧ IsImmersion i ∧
        (∀ b, π (i b) ∈ (C : Set X) \ (C' : Set X)) ∧
        ∃ (P : Scheme.{u}) (b : P ⟶ B) (a : P ⟶ G.arrows.left), IsPullback b a i G.target.left ∧
          ∀ (D : Scheme.{u}) (d : D ⟶ G.objects.left),
            (∀ z, π (d z) ∈ (C : Set X) \ (C' : Set X)) →
            IsFinite (pullback.snd (a ≫ G.source.left) d) ∧
            Surjective (pullback.snd (a ≫ G.source.left) d) := by
  obtain ⟨C', hlt, H, p, hi, _, hr, pb, Z, g, W, hz, _, hg, _, hw, hf, hs⟩ :=
    exists_slice_over_closed_quotient G π hp horbit C hne
  let j := p.mapObjects.left
  have inv (x : H.arrows.left) : H.source.left x ∈ W ↔ H.target.left x ∈ W := by
    rw [hw, hw, (horbit _ _).mpr ⟨p.mapArrows.left x, ?_, ?_⟩]
    · exact congrArg (fun f : H.arrows.left ⟶ G.objects.left => f x) p.map_source_left
    · exact congrArg (fun f : H.arrows.left ⟶ G.objects.left => f x) p.map_target_left
  let f := pullback.snd g H.target.left ≫ H.source.left
  obtain ⟨b, hb⟩ := exists_pullback_slice_restrict_open g H.target.left H.source.left W inv
  have sq := hb.flip.paste_horiz ((isPullback_target_of_source p pb).map (Over.forget S))
  refine ⟨C', hlt, _, _, isReduced_of_isOpenImmersion (g ⁻¹ᵁ W).ι,
    ?_, ?_, _, b, _, sq.flip, ?_⟩
  · change IsImmersion (((g ⁻¹ᵁ W).ι ≫ g) ≫ j)
    infer_instance
  · intro x
    refine ⟨?_, (hw _).mp x.property⟩
    exact show j (g ((g ⁻¹ᵁ W).ι x)) ∈ π ⁻¹' (C : Set X) from hr ▸ Set.mem_range_self _
  · intro D d hd
    have he : ((f ⁻¹ᵁ W).ι ≫ pullback.snd g H.target.left) ≫ p.mapArrows.left ≫ G.source.left =
        (f ∣_ W) ≫ W.ι ≫ j := by
      rw [p.map_source_left, ← Category.assoc (f ∣_ W), morphismRestrict_ι]
      simp only [f, j, Category.assoc]
    change IsFinite (pullback.snd ((((f ⁻¹ᵁ W).ι ≫ pullback.snd g H.target.left) ≫
      p.mapArrows.left) ≫ G.source.left) d) ∧ Surjective (pullback.snd
      ((((f ⁻¹ᵁ W).ι ≫ pullback.snd g H.target.left) ≫ p.mapArrows.left) ≫ G.source.left) d)
    rw [Category.assoc, he]
    apply finite_surjective_pullback_over_immersion
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ : d x ∈ Set.range j := by rw [show Set.range j = _ from hr]; exact (hd x).1
    have hyW : y ∈ W := (hw y).mpr (by rw [show p.mapObjects.left y = d x from hy]; exact (hd x).2)
    exact ⟨⟨y, hyW⟩, hy⟩

end HodgeAtoms.Stack

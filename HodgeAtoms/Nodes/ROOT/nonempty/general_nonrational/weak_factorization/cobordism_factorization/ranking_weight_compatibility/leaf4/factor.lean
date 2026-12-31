module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A morphism from a reduced scheme to `P` whose values on a dense subset of its points lie
in the image of a closed immersion `j : Y ⟶ P` factors through `j`; if both maps lie over
`X`, the factorisation also lies over `X`. -/
theorem factor_through_closed_immersion_of_dense
    {B X P Y : Scheme} [AlgebraicGeometry.IsReduced B]
    {π : B ⟶ X} {p : P ⟶ X} {s : Y ⟶ X}
    {j : Y ⟶ P} [IsClosedImmersion j] (hj : j ≫ p = s)
    {g : B ⟶ P} (hg : g ≫ p = π)
    {S : Set B} (hS : Dense S)
    (hland : ∀ b ∈ S, g b ∈ Set.range j) :
    ∃ q : B ⟶ Y, q ≫ j = g ∧ q ≫ s = π := by
  have hrange : Set.range g ⊆ Set.range j := by
    rintro _ ⟨b, rfl⟩
    have hb : b ∈ closure S := by
      rw [hS.closure_eq]
      exact Set.mem_univ b
    have himg : g b ∈ closure (g '' S) :=
      image_closure_subset_closure_image g.continuous ⟨b, hb, rfl⟩
    have hsub : g '' S ⊆ Set.range j := by
      rintro _ ⟨b, hbS, rfl⟩
      exact hland b hbS
    exact closure_minimal hsub j.isClosedEmbedding.isClosed_range himg
  obtain ⟨q, hq⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion j g hrange
  refine ⟨q, hq, ?_⟩
  rw [← hj, ← Category.assoc, hq, hg]

/-- Over-category form: a morphism over `S` from a reduced source scheme whose
restriction along a dense-range chart factors through a closed immersion over `S`
itself factors through it, and the factorisation agrees with the given map on the
chart. -/
theorem exists_comp_eq_of_denseRange_comp {S : Scheme} {G A Y P : Over S}
    (c : G ⟶ A) (hc : DenseRange c.left) [AlgebraicGeometry.IsReduced A.left]
    {i : Y ⟶ P} [IsClosedImmersion i.left]
    {g : A ⟶ P} {h : G ⟶ Y} (hg : c ≫ g = h ≫ i) :
    ∃ f : A ⟶ Y, c ≫ f = h ∧ f ≫ i = g := by
  have hgleft : c.left ≫ g.left = h.left ≫ i.left := by
    have h1 := congrArg Over.Hom.left hg
    simpa only [Over.comp_left] using h1
  obtain ⟨q, hq, hqS⟩ := factor_through_closed_immersion_of_dense
    (π := A.hom) (p := P.hom) (s := Y.hom) (j := i.left) (g := g.left)
    (S := Set.range c.left) i.w g.w hc (fun b hb => by
      obtain ⟨t, rfl⟩ := hb
      exact ⟨h.left t, by
        have h2 := congrArg (fun φ : G.left ⟶ P.left => φ t) hgleft
        simpa only [Scheme.Hom.comp_apply] using h2.symm⟩)
  let f : A ⟶ Y := Over.homMk q hqS
  refine ⟨f, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    have hcomp : (c ≫ f).left ≫ i.left = h.left ≫ i.left := by
      simp only [Over.comp_left]
      change (c.left ≫ q) ≫ i.left = h.left ≫ i.left
      rw [Category.assoc, hq, hgleft]
    exact (cancel_mono i.left).mp hcomp
  · apply Over.OverMorphism.ext
    show (f ≫ i).left = g.left
    simp only [Over.comp_left]
    exact hq

end HodgeAtoms

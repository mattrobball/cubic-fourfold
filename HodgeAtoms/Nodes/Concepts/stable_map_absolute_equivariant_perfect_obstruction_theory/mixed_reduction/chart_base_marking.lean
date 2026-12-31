module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.total_arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public import Mathlib.CategoryTheory.Comma.Over.Basic
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
universe u
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A comparison through a functor preserving the test scheme gives an
isomorphism of the base diagrams whose components are identifications. -/
theorem mixedChartBaseMarking {S : Scheme.{u}}
    {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {C D : Type*} [Category* C] [Category* D]
    (p : C ⥤ Over S) (b : D ⥤ Over S) (Φ : C ⥤ D) (h : Φ ⋙ b = p)
    (T : P.CoGrothendieck ⥤ C) (W : P.CoGrothendieck ⥤ D) (α : T ⋙ Φ ≅ W)
    (i : (T ⋙ p) ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget P)
    (j : (W ⋙ b) ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget P)
    (hi : ∀ x, ∃ h, i.hom.app x = eqToHom h)
    (hj : ∀ x, ∃ h, j.hom.app x = eqToHom h) :
    ∃ g : T ⋙ p ≅ W ⋙ b,
      (∀ x, ∃ h, g.hom.app x = eqToHom h) ∧
      (∀ x, ∃ h, b.map (α.hom.app x) = eqToHom h) ∧
      ∀ x, (g.hom.app x).left ≫ j.hom.app x = i.hom.app x := by
  subst p
  let g := (Functor.associator T Φ b).symm ≪≫ Functor.isoWhiskerRight α b
  have e (x) : (g.hom.app x).left ≫ j.hom.app x = i.hom.app x :=
    mixedVerticalComparison i j (Functor.isoWhiskerRight g (Over.forget S)) x
  have hg (x) : ∃ h, g.hom.app x = eqToHom h := by
    obtain ⟨d, hd⟩ := eqToHom_of_comp (f := (g.hom.app x).left) (hj x) ((e x).symm ▸ hi x)
    have aux {U V : Over S} (f : U ⟶ V) (h : U.left = V.left) (w : f.left = eqToHom h) :
        ∃ h, f = eqToHom h := by
      have eq : U = V := by
        have hh := Over.w f
        rw [w] at hh
        obtain ⟨U, ⟨⟩, u⟩ := U
        obtain ⟨V, ⟨⟩, v⟩ := V
        change U = V at h
        subst V
        change 𝟙 U ≫ v = u at hh
        rw [Category.id_comp] at hh
        subst u
        rfl
      subst V
      exact ⟨rfl, Over.OverMorphism.ext w⟩
    exact aux _ d hd
  refine ⟨g, hg, fun x => ?_, e⟩
  have he : g.hom.app x = 𝟙 _ ≫ b.map (α.hom.app x) := rfl
  rw [Category.id_comp] at he
  exact he ▸ hg x
end HodgeAtoms.Stack

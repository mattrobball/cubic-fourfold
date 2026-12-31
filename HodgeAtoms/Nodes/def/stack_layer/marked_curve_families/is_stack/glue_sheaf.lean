module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.glue_sheaf.underlying
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.glue_sheaf.sections
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamiliesAnyGenus

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Glue the fppf sheaves underlying a marked curve descent datum of any genus and glue its
sections. -/
@[blueprint "marked_curve_families_glue_sheaf"]
theorem markedCurveFamilies_glueSheaf (n : ℕ) {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (D : (markedCurveFamiliesAnyGenus.{u} n).DescentData f) :
    ∃ (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
      (s : Fin n → (yoneda.obj T ⟶ X))
      (a : ∀ i, (D.obj i).of.space.left.obj ⟶ X),
      Presheaf.IsSheaf Scheme.fppfTopology X ∧
      (∀ j, s j ≫ π = 𝟙 _) ∧
      (∀ i, IsPullback (a i) (D.obj i).of.space.hom.hom π (yoneda.map (f i))) ∧
      (∀ i j, ((D.obj i).of.marking j).hom ≫ a i = yoneda.map (f i) ≫ s j) ∧
      ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
        (D.hom q g h hg hh).iso.hom.1.left.hom ≫
            pullback.fst (D.obj k).of.space.hom.hom (yoneda.map h) ≫ a k =
          pullback.fst (D.obj i).of.space.hom.hom (yoneda.map g) ≫ a i := by
  obtain ⟨X, π, a, hX, ha, hcompat, hmarkBase, hmarkCompat⟩ :=
    markedCurveFamilies_glueSheafUnderlying n f hcover D
  let m : Fin n → ∀ i, yoneda.obj (U i) ⟶ X :=
    fun j i ↦ ((D.obj i).of.marking j).hom ≫ a i
  obtain ⟨s, hs, hsections⟩ := markedCurveFamilies_glueSheafSections n f hcover X π hX m
    (by
      intro i j
      exact hmarkBase i j)
    (by
      intro j V q i k g h hg hh
      exact hmarkCompat j V q i k g h hg hh)
  exact ⟨X, π, s, a, hX, hs, ha, hsections, hcompat⟩

end HodgeAtoms.Stack

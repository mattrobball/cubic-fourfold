module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Adjunction.Basic
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.Bound07QAHypotheses

open CategoryTheory Pretriangulated

namespace HodgeAtoms.Stack

universe u v w

/-- Pullback and evaluation detect degree-one maps out of a nonpositive complex
when the coefficient comparison to the right adjoint is invertible on H⁰. -/
public theorem degreeOne_pullback_evaluation_injective
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type*} [Category* D]
    {F : DerivedCategory.{w} C ⥤ D} {G : D ⥤ DerivedCategory.{w} C} (adj : F ⊣ G)
    (L M : DerivedCategory.{w} C) [L.IsLE 0] [M.IsLE 0] [M.IsGE 0]
    {N N' : D} [(G.obj N).IsGE 0] (u₀ : M ⟶ G.obj N)
    (hu : IsIso ((DerivedCategory.homologyFunctor C 0).map u₀))
    (s : (G.obj N)⟦(1 : ℤ)⟧ ≅ G.obj N') :
    Function.Injective (fun ξ : L ⟶ M⟦(1 : ℤ)⟧ =>
      F.map ξ ≫ (adj.homEquiv _ N').symm (u₀⟦(1 : ℤ)⟧' ≫ s.hom)) := by
  intro ξ η he
  change F.map ξ ≫ (adj.homEquiv _ N').symm (u₀⟦(1 : ℤ)⟧' ≫ s.hom) =
    F.map η ≫ (adj.homEquiv _ N').symm (u₀⟦(1 : ℤ)⟧' ≫ s.hom) at he
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm] at he
  have hw := (adj.homEquiv L N').symm.injective he
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← sub_eq_zero,
    ← Preadditive.sub_comp] at hw
  obtain ⟨Z, f, g, ht⟩ := distinguished_cocone_triangle u₀
  have : (Triangle.mk u₀ f g).obj₁.IsGE 0 := inferInstanceAs (M.IsGE 0)
  have : (Triangle.mk u₀ f g).obj₁.IsLE 0 := inferInstanceAs (M.IsLE 0)
  have : (Triangle.mk u₀ f g).obj₂.IsGE 0 := inferInstanceAs ((G.obj N).IsGE 0)
  have := Stacks.Triangulated.isGE_obj₃_sub_one _ ht 0
  have : (Triangle.mk u₀ f g).obj₃.IsGE 1 :=
    Stacks.Triangulated.isGE_obj₃_of_isIso_homologyMap _ ht 0 1 rfl hu
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₁ _ ht (ξ - η) hw
  have hz := DerivedCategory.TStructure.t.zero a 0 1
  exact sub_eq_zero.mp (ha.trans (by rw [hz, Limits.zero_comp]))

end HodgeAtoms.Stack

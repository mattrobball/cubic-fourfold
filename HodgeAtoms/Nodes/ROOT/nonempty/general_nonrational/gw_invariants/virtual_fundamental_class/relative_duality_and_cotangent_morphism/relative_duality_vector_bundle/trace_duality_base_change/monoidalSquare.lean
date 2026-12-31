module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal squares for strong monoidal functors

The naturality square of a monoidal natural transformation between composites of
strong monoidal functors, written with the comonoid structure maps. This is the
tensor-compatibility hypothesis of `HodgeAtoms.baseChange_lax_tensor` specialised to
strong monoidal functors, where no oplax structure remains in the conclusion.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {L : B ⥤ A} {L' : B' ⥤ A'} {K : A ⥤ A'} {G : B ⥤ B'}
  [L.Monoidal] [L'.Monoidal] [K.Monoidal] [G.Monoidal]

/-- The naturality of a monoidal natural transformation `s : G ⋙ L' ⟶ L ⋙ K` between
strong monoidal functors, after pushing past the monoidal structure maps of `G` and
`L`. This is the hypothesis `hs` of `HodgeAtoms.baseChange_lax_tensor` with the oplax
functor `L` strong. -/
@[blueprint "monoidal_square"]
theorem monoidalSquare (s : G ⋙ L' ⟶ L ⋙ K) [NatTrans.IsMonoidal s] (U V : B) :
    L'.map (μ G U V) ≫ s.app (U ⊗ V) ≫ K.map (δ L U V) =
      δ L' (G.obj U) (G.obj V) ≫ (s.app U ⊗ₘ s.app V) ≫ μ K (L.obj U) (L.obj V) := by
  have h1 := NatTrans.IsMonoidal.tensor (τ := s) U V
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h1
  have key : μ L' (G.obj U) (G.obj V) ≫ L'.map (μ G U V) ≫ s.app (U ⊗ V) ≫
        K.map (δ L U V) =
      μ L' (G.obj U) (G.obj V) ≫ δ L' (G.obj U) (G.obj V) ≫
        (s.app U ⊗ₘ s.app V) ≫ μ K (L.obj U) (L.obj V) := by
    rw [reassoc_of% h1, ← Functor.map_comp, Functor.Monoidal.μ_δ L U V,
      Functor.map_id, Category.comp_id,
      ← Category.assoc (μ L' (G.obj U) (G.obj V)) (δ L' (G.obj U) (G.obj V)) _,
      Functor.Monoidal.μ_δ L' (G.obj U) (G.obj V), Category.id_comp]
  exact (cancel_epi (μ L' (G.obj U) (G.obj V))).mp key

end HodgeAtoms

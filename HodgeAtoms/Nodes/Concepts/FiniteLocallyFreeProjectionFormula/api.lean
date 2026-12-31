module

public import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula
import all HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula

public section

open CategoryTheory MonoidalCategory

universe u v

/-- The adjunction transpose of the projection morphism is its defining
composite of the monoidal comparison and the counit. -/
theorem HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula_transpose
    {C : Type u} {D : Type v}
    [Category.{u} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.Monoidal] (R : D ⥤ C) (adj : L ⊣ R) (M : D) (E : C) :
    L.map (HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula
        L R adj M E) ≫ adj.counit.app (M ⊗ L.obj E) =
      (Functor.Monoidal.μIso L (R.obj M) E).inv ≫
        (adj.counit.app M ⊗ₘ 𝟙 (L.obj E)) := by
  have h := (adj.homEquiv (R.obj M ⊗ E) (M ⊗ L.obj E)).symm_apply_apply
    ((Functor.Monoidal.μIso L (R.obj M) E).symm.hom ≫
      (adj.counit.app M ⊗ₘ 𝟙 (L.obj E)))
  rw [Adjunction.homEquiv_symm_apply] at h
  simpa [HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula] using h

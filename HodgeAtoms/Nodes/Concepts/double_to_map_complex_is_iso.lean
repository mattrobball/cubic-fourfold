module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms

/-- Applying a zero-preserving functor to a two-term complex gives the canonical
degreewise comparison isomorphism, for any complex shape. -/
@[blueprint "double_to_map_complex_is_iso"]
theorem doubleToMapComplexIsIso
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {X Y : C} (d : X ⟶ Y) {ι : Type*} {c : ComplexShape ι} {i j : ι}
    (h : c.Rel i j) (hne : i ≠ j) : IsIso (doubleToMapHomologicalComplex F d h hne) := by
  have (k : ι) : IsIso ((doubleToMapHomologicalComplex F d h hne).f k) := by
    by_cases hi : k = i
    · subst k
      rw [doubleToMapHomologicalComplex_f₀]
      infer_instance
    by_cases hj : k = j
    · subst k
      rw [doubleToMapHomologicalComplex_f₁]
      infer_instance
    exact (isZero_double_X (F.map d) h k hi hj).isIso
      (F.map_isZero (isZero_double_X d h k hi hj)) _
  exact HomologicalComplex.Hom.isIso_of_components _

end HodgeAtoms

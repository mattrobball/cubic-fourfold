module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public section
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.mappingCone

namespace HodgeAtoms
variable {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
  (F : B ⥤ B') [F.Additive] {K L K' L' : CochainComplex B ℤ}

/-- Applying an additive functor termwise preserves the cone map of a homotopy square. -/
theorem coneSpecialization_transferCone (f : K ⟶ L) (d : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (H : Homotopy (f ≫ b) (a ≫ d)) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ H' : Homotopy (R.map f ≫ R.map b) (R.map a ≫ R.map d),
      R.map (mapOfHomotopy H) ≫ (mapHomologicalComplexIso d F).hom =
        (mapHomologicalComplexIso f F).hom ≫ mapOfHomotopy H' := by
  intro R
  let H' : Homotopy (R.map f ≫ R.map b) (R.map a ≫ R.map d) :=
    { F.mapHomotopy H with
      comm := by
        intro i
        have h := (F.mapHomotopy H).comm i
        simp only [Functor.map_comp] at h
        exact h }
  refine ⟨H', ?_⟩
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n
  apply mappingCone.ext_from _ (n+1) n rfl <;>
    simp [mapHomologicalComplexIso, mapHomologicalComplexXIso, H', R,
      Preadditive.comp_add, Preadditive.add_comp] <;>
    rw [← F.map_comp] <;> simp

/-- The canonical map from a cone to the third term of a short complex commutes
with the comparison for termwise application of an additive functor. -/
theorem coneSpecialization_transferDesc (f : K ⟶ L) (u : L ⟶ L') (w : f ≫ u = 0) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    R.map (descShortComplex (ShortComplex.mk f u w)) =
      (mapHomologicalComplexIso f F).hom ≫
        descShortComplex (ShortComplex.mk (R.map f) (R.map u) (by rw [← R.map_comp, w, R.map_zero])) := by
  intro R
  rw [← Iso.inv_comp_eq]
  ext n
  apply mappingCone.ext_from _ (n+1) n rfl <;>
    simp [mapHomologicalComplexIso, mapHomologicalComplexXIso, R,
      Preadditive.add_comp, ← F.map_comp, descShortComplex]

end HodgeAtoms

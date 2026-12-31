module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingConeMapNaturality
public section
open CategoryTheory CategoryTheory.Limits CochainComplex DerivedCategory
namespace HodgeAtoms

/-- A comparison of towers over a change of site preserves the projection
from the composition cone, provided the identity corner at the destination
is acyclic. -/
theorem coneSpecialization_transferProjection
    {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B')
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {X Y K Z : CochainComplex B ℤ}
    (d : X ⟶ Y) (v : K ⟶ Z) (x : X ⟶ K) (y : Y ⟶ Z) (sq : d ≫ y = x ≫ v)
    (p : Q.obj (mappingCone d) ⟶ Q.obj Z)
    (hp : p ≫ Q.map (mappingCone.inr v) = Q.map (mappingCone.map d v x y sq))
    {X' Y' K' Z' : CochainComplex B' ℤ}
    (d' : X' ⟶ Y') (v' : K' ⟶ Z') (x' : X' ⟶ K') (y' : Y' ⟶ Z')
    (sq' : d' ≫ y' = x' ≫ v') (hk' : IsZero (Q.obj K'))
    (p' : Q.obj (mappingCone d') ⟶ Q.obj Z')
    (hp' : p' ≫ Q.map (mappingCone.inr v') = Q.map (mappingCone.map d' v' x' y' sq')) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (a : R.obj X ⟶ X') (b : R.obj Y ⟶ Y') (c : R.obj K ⟶ K') (z : R.obj Z ⟶ Z')
      (top : R.map d ≫ b = a ≫ d') (_ : R.map v ≫ z = c ≫ v'),
      R.map x ≫ c = a ≫ x' → R.map y ≫ z = b ≫ y' →
      G.map p ≫ (η.app Z).hom ≫ Q.map z =
        (η.app (mappingCone d)).hom ≫ Q.map (mappingCone.mapHomologicalComplexIso d F).hom ≫
          Q.map (mappingCone.map (R.map d) d' a b top) ≫ p' := by
  intro R a b c z top bottom left back
  have : IsIso (Q.map (mappingCone.inr v')) :=
    (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _
      (DerivedCategory.mappingCone_triangle_distinguished v')).mp hk'
  have right : z ≫ mappingCone.inr v' = R.map (mappingCone.inr v) ≫
      (mappingCone.mapHomologicalComplexIso v F).hom ≫
        mappingCone.map (R.map v) v' c z bottom := by
    rw [← Category.assoc, mappingCone.map_inr, mappingCone.map_eq_mapOfHomotopy,
      mappingCone.triangleMapOfHomotopy_comm₂]
  have cube : R.map (mappingCone.map d v x y sq) ≫
      (mappingCone.mapHomologicalComplexIso v F).hom ≫
        mappingCone.map (R.map v) v' c z bottom =
      (mappingCone.mapHomologicalComplexIso d F).hom ≫
        mappingCone.map (R.map d) d' a b top ≫ mappingCone.map d' v' x' y' sq' := by
    rw [← Category.assoc, mappingCone.mapHomologicalComplexIso_naturality,
      Category.assoc, ← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 2
  have nat {U V : CochainComplex B ℤ} (m : U ⟶ V) :
      (η.app U).hom ≫ Q.map (R.map m) = G.map (Q.map m) ≫ (η.app V).hom :=
    (η.hom.naturality m).symm
  rw [← cancel_mono (Q.map (mappingCone.inr v')), Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, hp', ← Q.map_comp z, right,
    Q.map_comp (R.map _), ← Category.assoc (η.app Z).hom, nat, ← Category.assoc,
    ← Category.assoc, ← G.map_comp, hp, ← nat,
    Category.assoc, ← Q.map_comp, cube, Q.map_comp, Q.map_comp]
end HodgeAtoms

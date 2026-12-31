module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public section

open CategoryTheory CategoryTheory.Limits CochainComplex DerivedCategory
namespace HodgeAtoms

/-- Project the cone through an arrow whose source is acyclic. Keeping the
defining equality after the right inclusion makes the projection natural
for every strict comparison of squares. -/
theorem coneSpecialization_coneProjection {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {X Y K Z : CochainComplex B ℤ}
    (d : X ⟶ Y) (v : K ⟶ Z) (x : X ⟶ K) (y : Y ⟶ Z) (sq : d ≫ y = x ≫ v)
    (hk : IsZero (Q.obj K)) :
    ∃ p : Q.obj (mappingCone d) ⟶ Q.obj Z,
      p ≫ Q.map (mappingCone.inr v) = Q.map (mappingCone.map d v x y sq) ∧
      Q.map (mappingCone.inr d) ≫ p = Q.map y ∧
      ∀ {X' Y' K' Z' : CochainComplex B ℤ}
        (d' : X' ⟶ Y') (v' : K' ⟶ Z') (x' : X' ⟶ K') (y' : Y' ⟶ Z')
        (sq' : d' ≫ y' = x' ≫ v') (_ : IsZero (Q.obj K'))
        (p' : Q.obj (mappingCone d') ⟶ Q.obj Z'),
        p' ≫ Q.map (mappingCone.inr v') = Q.map (mappingCone.map d' v' x' y' sq') →
        ∀ (a : X ⟶ X') (b : Y ⟶ Y') (c : K ⟶ K') (z : Z ⟶ Z')
          (top : d ≫ b = a ≫ d') (_ : v ≫ z = c ≫ v'),
          x ≫ c = a ≫ x' → y ≫ z = b ≫ y' →
          p ≫ Q.map z = Q.map (mappingCone.map d d' a b top) ≫ p' := by
  have inc {U V : CochainComplex B ℤ} (u : U ⟶ V) (h : IsZero (Q.obj U)) :
      IsIso (Q.map (mappingCone.inr u)) :=
    (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _
      (DerivedCategory.mappingCone_triangle_distinguished u)).mp h
  have right {U V U' V' : CochainComplex B ℤ} (f : U ⟶ V) (g : U' ⟶ V')
      (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g) :
      mappingCone.inr f ≫ mappingCone.map f g a b h = b ≫ mappingCone.inr g := by
    rw [mappingCone.map_eq_mapOfHomotopy, mappingCone.triangleMapOfHomotopy_comm₂]
  have := inc v hk
  let p := Q.map (mappingCone.map d v x y sq) ≫ inv (Q.map (mappingCone.inr v))
  have hp : p ≫ Q.map (mappingCone.inr v) = Q.map (mappingCone.map d v x y sq) := by
    simp [p]
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← cancel_mono (Q.map (mappingCone.inr v)), Category.assoc, hp,
      ← Functor.map_comp, right, Functor.map_comp]
  intro X' Y' K' Z' d' v' x' y' sq' hk' p' hp' a b c z top bottom left back
  have := inc v' hk'
  have cube : mappingCone.map d v x y sq ≫ mappingCone.map v v' c z bottom =
      mappingCone.map d d' a b top ≫ mappingCone.map d' v' x' y' sq' := by
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
  rw [← cancel_mono (Q.map (mappingCone.inr v')), Category.assoc p, Category.assoc _ p', hp',
    ← Q.map_comp z, ← right v v' c z bottom, Q.map_comp (mappingCone.inr v), ← Category.assoc p, hp,
    ← Functor.map_comp, cube, Functor.map_comp]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.Deformation.Artin.FormalObject.TruncationPullback

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The lifted comparison is Cartesian and étale on the centre when its restriction is
the original étale map after base change along the first projection. -/
theorem coneSpecialization_centreSquare {R A S : Type} [CommRing R] [CommRing A] [CommRing S]
    (I : Ideal A) (U : Ideal R) (f : A →+* S) (g : R →+* S)
    (a : R ⧸ U →+* A ⧸ I)
    [Etale (Spec.map (CommRingCat.ofHom f))] [Etale (Spec.map (CommRingCat.ofHom a))]
    (eq : I.map f = U.map g)
    (lift : ∀ x y, a (Ideal.Quotient.mk U x) = Ideal.Quotient.mk I y → g x - f y ∈ I.map f) :
    ∃ q : Spec (.of (S ⧸ I.map f)) ⟶ Spec (.of (R ⧸ U)), Etale q ∧
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f)))) q
        (Spec.map (CommRingCat.ofHom g)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U))) := by
  let := f.toAlgebra
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.CommRingCat.isPushout_quotientMap I (I.map f) rfl)
  let p := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  have hp : Etale (Spec.map (CommRingCat.ofHom p)) :=
    MorphismProperty.of_isPullback (P := @Etale) sq (by infer_instance)
  have he : U ≤ Ideal.comap g (I.map f) := Ideal.map_le_iff_le_comap.mp eq.ge
  let r := Ideal.quotientMap (I.map f) g he
  have er : r = p.comp a := by
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (a (Ideal.Quotient.mk U x))
    change Ideal.Quotient.mk (I.map f) (g x) = p (a (Ideal.Quotient.mk U x))
    rw [← hy]
    exact Ideal.Quotient.eq.mpr (lift x y hy.symm)
  refine ⟨Spec.map (CommRingCat.ofHom r), ?_, ?_⟩
  · rw [er]
    change Etale (Spec.map (CommRingCat.ofHom a ≫ CommRingCat.ofHom p))
    rw [Spec.map_comp]
    infer_instance
  · let := g.toAlgebra
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (Stacks.CommRingCat.isPushout_quotientMap U (I.map f) eq)

end HodgeAtoms.Stack

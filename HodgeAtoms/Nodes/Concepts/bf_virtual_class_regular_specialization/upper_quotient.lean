module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_geometry

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Factorization through a map of affine schemes is unchanged by a
coordinate isomorphism of the source of the map. -/
theorem regularSpecialization_factorEquiv {S T A : Type} [CommRing S] [CommRing T] [CommRing A]
    (b : S →+* T) (E : T ≃+* A) {Y : Scheme.{0}} (y : Y ⟶ Spec (.of S)) :
    (∃ z : Y ⟶ Spec (.of T), z ≫ Spec.map (CommRingCat.ofHom b) = y) ↔
    ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom (E.toRingHom.comp b)) = y := by
  have h : Spec.map (CommRingCat.ofHom (E.toRingHom.comp b)) =
      Spec.map (CommRingCat.ofHom E.toRingHom) ≫ Spec.map (CommRingCat.ofHom b) :=
    Spec.map_comp (CommRingCat.ofHom b) (CommRingCat.ofHom E.toRingHom)
  rw [h]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z ≫ Spec.map (CommRingCat.ofHom E.symm.toRingHom), ?_⟩
    rw [Category.assoc, ← Category.assoc (Spec.map _), ← Spec.map_comp]
    have he : CommRingCat.ofHom E.toRingHom ≫ CommRingCat.ofHom E.symm.toRingHom = 𝟙 (CommRingCat.of T) :=
      CommRingCat.hom_ext (RingHom.ext E.symm_apply_apply)
    rw [he, Spec.map_id, Category.id_comp]
  · rintro ⟨z, rfl⟩
    exact ⟨z ≫ _, Category.assoc _ _ _⟩

/-- A graded quotient transported by an isomorphism kills the pulled
centre ideal and descends to the centre quotient. -/
theorem regularSpecialization_upperQuotient {R R' S T : Type}
    [CommRing R] [CommRing R'] [CommRing S] [CommRing T] [Algebra R S]
    (f : R →+* R') (I J : Ideal R) (hi : I = RingHom.ker f)
    (J' : Ideal R') (h : J ≤ J'.comap f)
    (F : S →ₐ[R] J.AssociatedGraded) (G : S →+* T) (hg : Function.Surjective G)
    (E : T ≃+* J'.AssociatedGraded)
    (he : E.toRingHom.comp G = (Ideal.AssociatedGraded.map f h).comp F.toRingHom) :
    let L := I.map (algebraMap R S)
    ∃ b : S ⧸ L →+* T, b.comp (Ideal.Quotient.mk L) = G ∧ Function.Surjective b ∧
      (E.toRingHom.comp b).comp (Ideal.Quotient.mk L) =
        (Ideal.AssociatedGraded.map f h).comp F.toRingHom := by
  intro L
  have hz : L ≤ RingHom.ker G := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    have hfr : f r = 0 := RingHom.mem_ker.mp (hi ▸ hr : r ∈ RingHom.ker f)
    apply RingHom.mem_ker.mpr
    apply E.injective
    refine (DFunLike.congr_fun he (algebraMap R S r)).trans ?_
    change Ideal.AssociatedGraded.map f h (F (algebraMap R S r)) = E 0
    rw [F.commutes, Ideal.AssociatedGraded.map_algebraMap, hfr, map_zero, map_zero]
  let b := Ideal.Quotient.lift L G (fun x hx => RingHom.mem_ker.mp (hz hx))
  refine ⟨b, rfl, ?_, he⟩
  intro t
  obtain ⟨s, rfl⟩ := hg t
  exact ⟨Ideal.Quotient.mk L s, rfl⟩
end HodgeAtoms.Stack

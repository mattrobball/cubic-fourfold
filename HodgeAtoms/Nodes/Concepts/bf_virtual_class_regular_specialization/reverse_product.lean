module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_product

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Base-first form of the upper product: if the ambient scalar
extension factors through a quotient followed by a flat map, the
iterated cone in the product of the new ambient with the original
cone is the inverse image of the cone over that quotient. -/
theorem regularSpecialization_reverseProduct {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] (I : Ideal R) (L : Ideal S) (f : R →+* S) (hf : Function.Surjective f)
    (e : L = I.map f) (h : I ≤ L.comap f) (g : S →+* A) (hg : g.Flat)
    (eg : g.comp f = algebraMap R A) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    let K := I.map (algebraMap R A)
    let c : CommRingCat.of I.AssociatedGraded ⟶ CommRingCat.of L.AssociatedGraded :=
      CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)
    let d : CommRingCat.of I.AssociatedGraded ⟶ CommRingCat.of (A ⊗[R] I.AssociatedGraded) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    let t : CommRingCat.of (A ⊗[R] I.AssociatedGraded) ⟶ CommRingCat.of K.AssociatedGraded :=
      CommRingCat.ofHom (normalConeBaseChangeAlgebra A I).toRingHom
    ∃ h' : L ≤ K.comap g, IsPushout c d
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map g h')) t := by
  intro K c d t
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  obtain ⟨h', hup⟩ := regularSpecialization_upperProduct I L f hf e h g hg eg
  let commIso : CommRingCat.of (I.AssociatedGraded ⊗[R] A) ≅
      CommRingCat.of (A ⊗[R] I.AssociatedGraded) :=
    { hom := CommRingCat.ofHom (Algebra.TensorProduct.comm R I.AssociatedGraded A).toRingHom
      inv := CommRingCat.ofHom (Algebra.TensorProduct.comm R A I.AssociatedGraded).toRingHom
      hom_inv_id := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change (Algebra.TensorProduct.comm R A I.AssociatedGraded)
            ((Algebra.TensorProduct.comm R I.AssociatedGraded A) x) = x
        induction x using TensorProduct.inductionOn with
        | tmul a b => simp [Algebra.TensorProduct.comm_tmul]
        | add x y hx hy => simp [hx, hy]
      inv_hom_id := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change (Algebra.TensorProduct.comm R I.AssociatedGraded A)
            ((Algebra.TensorProduct.comm R A I.AssociatedGraded) x) = x
        induction x using TensorProduct.inductionOn with
        | tmul a b => simp [Algebra.TensorProduct.comm_tmul]
        | add x y hx hy => simp [hx, hy] }
  refine ⟨h', hup.of_iso (Iso.refl _) (Iso.refl _) commIso (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (Algebra.TensorProduct.comm R I.AssociatedGraded A)
        (Algebra.TensorProduct.includeLeftRingHom x) =
      (Algebra.TensorProduct.includeRight :
        I.AssociatedGraded →ₐ[R] A ⊗[R] I.AssociatedGraded) x
    simp [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.comm_tmul]
  · simp
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (normalConeBaseChangeAlgebra A I)
        ((Algebra.TensorProduct.comm R I.AssociatedGraded A) x) =
      (normalConeBaseChangeAlgebra A I)
        ((Algebra.TensorProduct.comm R I.AssociatedGraded A) x)
    rfl

end HodgeAtoms.Stack

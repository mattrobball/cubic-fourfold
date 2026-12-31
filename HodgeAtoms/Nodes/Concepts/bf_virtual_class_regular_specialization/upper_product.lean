module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_pushout
public import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- If the ambient scalar extension factors through a quotient followed
by a flat map, the iterated cone in the product is the inverse image
of the cone over that quotient. -/
theorem regularSpecialization_upperProduct {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] (I : Ideal R) (L : Ideal S) (f : R →+* S) (hf : Function.Surjective f)
    (e : L = I.map f) (h : I ≤ L.comap f) (g : S →+* A) (hg : g.Flat)
    (eg : g.comp f = algebraMap R A) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    let K := I.map (algebraMap R A)
    let c : CommRingCat.of I.AssociatedGraded ⟶ CommRingCat.of L.AssociatedGraded :=
      CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)
    let d : CommRingCat.of I.AssociatedGraded ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] A) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    let t : CommRingCat.of (I.AssociatedGraded ⊗[R] A) ⟶ CommRingCat.of K.AssociatedGraded :=
      CommRingCat.ofHom ((normalConeBaseChangeAlgebra A I).toRingHom.comp
        (Algebra.TensorProduct.comm R I.AssociatedGraded A).toRingHom)
    ∃ h' : L ≤ K.comap g, IsPushout c d
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map g h')) t := by
  intro K c d t
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  have ek : K = L.map g := by rw [e, Ideal.map_map, eg]
  have h' : L ≤ K.comap g := by rw [ek]; exact Ideal.le_comap_map
  let b : CommRingCat.of L.AssociatedGraded ⟶ CommRingCat.of K.AssociatedGraded :=
    CommRingCat.ofHom (Ideal.AssociatedGraded.map g h')
  let a : CommRingCat.of A ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] A) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let v : CommRingCat.of A ⟶ CommRingCat.of K.AssociatedGraded :=
    CommRingCat.ofHom (algebraMap A K.AssociatedGraded)
  have hsq : c ≫ b = d ≫ t := by
    apply CommRingCat.hom_ext
    have he : I ≤ K.comap (g.comp f) := by rw [eg]; exact Ideal.le_comap_map
    change (Ideal.AssociatedGraded.map g h').comp (Ideal.AssociatedGraded.map f h) = _
    rw [Ideal.AssociatedGraded.map_comp g f h' h he]
    have ee : Ideal.AssociatedGraded.map (g.comp f) he =
        Ideal.AssociatedGraded.map (algebraMap R A) (I := I) Ideal.le_comap_map := by
      generalize g.comp f = u at eg he ⊢
      subst u
      rfl
    rw [ee]
    apply RingHom.ext
    intro x
    change _ = (1 : A) • Ideal.AssociatedGraded.map (algebraMap R A) (I := I) Ideal.le_comap_map x
    rw [one_smul]
  have hat : a ≫ t = v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (normalConeBaseChangeAlgebra A I) (algebraMap A (A ⊗[R] I.AssociatedGraded) x) = _
    exact (normalConeBaseChangeAlgebra A I).commutes x
  have gr := regularSpecialization_gradedPushout L K g hg ek h'
  have tens := CommRingCat.isPushout_tensorProduct R I.AssociatedGraded A
  refine ⟨h', IsPushout.mk' hsq ?_ ?_⟩
  · intro M u w hu hw
    apply gr.hom_ext hu
    change v ≫ u = v ≫ w
    rw [← hat, Category.assoc, Category.assoc, hw]
  · intro M u w hu
    have eq : CommRingCat.ofHom (algebraMap S L.AssociatedGraded) ≫ u =
        CommRingCat.ofHom g ≫ a ≫ w := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨r, rfl⟩ := hf x
      change u (algebraMap S L.AssociatedGraded (f r)) = w (a (g (f r)))
      rw [← Ideal.AssociatedGraded.map_algebraMap f h]
      refine (ConcreteCategory.congr_hom hu (algebraMap R I.AssociatedGraded r)).trans ?_
      have er := DFunLike.congr_fun eg r
      change g (f r) = algebraMap R A r at er
      rw [er]
      exact congrArg w (ConcreteCategory.congr_hom tens.w r)
    refine ⟨gr.desc u (a ≫ w) eq, gr.inl_desc _ _ _, ?_⟩
    apply tens.hom_ext
    · change d ≫ t ≫ _ = d ≫ w
      rw [← Category.assoc, ← hsq, Category.assoc, ← hu]
      exact congrArg (c ≫ ·) (gr.inl_desc _ _ _)
    · change a ≫ t ≫ _ = a ≫ w
      rw [← Category.assoc, hat]
      exact gr.inr_desc _ _ _

end HodgeAtoms.Stack

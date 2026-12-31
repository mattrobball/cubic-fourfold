module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_pushout
public import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Given the graded pushout, the stabilized product has the required Cartesian projection to the
original graded spectrum, and the two components of the cone map are
the graded comparison and the structure morphism. -/
theorem regularSpecialization_productProjectionOfPushout {P A R S : Type}
    [CommRing P] [CommRing A] [CommRing R] [CommRing S] [Algebra R S]
    (I₀ : Ideal P) (J : Ideal A) (I : Ideal R)
    (r : P →+* A) (g : P →+* R) (f : A →+* S)
    (hr : I₀ ≤ J.comap r) (hg : I₀ ≤ I.comap g)
    (push : IsPushout
      (CommRingCat.ofHom (algebraMap P I₀.AssociatedGraded) :
        CommRingCat.of P ⟶ CommRingCat.of I₀.AssociatedGraded) (CommRingCat.ofHom g)
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map g hg))
      (CommRingCat.ofHom (algebraMap R I.AssociatedGraded) :
        CommRingCat.of R ⟶ CommRingCat.of I.AssociatedGraded))
    (w : f.comp r = (algebraMap R S).comp g) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    let L := I.map (algebraMap R S)
    let V := Spec (.of (I.AssociatedGraded ⊗[R] S))
    let d : Spec (.of L.AssociatedGraded) ⟶ V :=
      Spec.map (CommRingCat.ofHom ((normalConeBaseChangeAlgebra S I).toRingHom.comp
        (Algebra.TensorProduct.comm R I.AssociatedGraded S).toRingHom))
    let x : V ⟶ Spec (.of I₀.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map g hg))
    let v : V ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    ∀ (hf : J ≤ L.comap f),
      IsPullback x v (Spec.map (CommRingCat.ofHom (algebraMap P I₀.AssociatedGraded)))
        (Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom r)) ∧
      d ≫ x = Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f hf)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map r hr) : CommRingCat.of I₀.AssociatedGraded ⟶ CommRingCat.of J.AssociatedGraded) ∧
      d ≫ v = Spec.map (CommRingCat.ofHom (algebraMap S L.AssociatedGraded)) := by
  intro L V d x v hf
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ push
  have tens := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R I.AssociatedGraded S)
  refine ⟨?_, ?_, ?_⟩
  · have ew : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom r) =
        Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ Spec.map (CommRingCat.ofHom g) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext w)
    rw [ew]
    exact tens.paste_horiz sq
  · have e : d ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom :
          CommRingCat.of I.AssociatedGraded ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] S)) =
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map (algebraMap R S)
          (I := I) Ideal.le_comap_map)) := by
      unfold d
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change (1 : S) • Ideal.AssociatedGraded.map (algebraMap R S) (I := I) Ideal.le_comap_map z = _
      exact one_smul S _
    unfold x
    rw [← Category.assoc, e, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    have le : I₀ ≤ L.comap ((algebraMap R S).comp g) := hg.trans (Ideal.comap_mono Ideal.le_comap_map)
    have le' : I₀ ≤ L.comap (f.comp r) := by rw [w]; exact le
    refine (Ideal.AssociatedGraded.map_comp (algebraMap R S) g Ideal.le_comap_map hg le).trans ?_
    refine Eq.trans ?_ (Ideal.AssociatedGraded.map_comp f r hf hr le').symm
    generalize f.comp r = u at w le' ⊢
    subst u
    rfl
  · unfold d v
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact (normalConeBaseChangeAlgebra S I).commutes z
end HodgeAtoms.Stack

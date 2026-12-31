module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_surjective

public section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The common zero scheme is closed in the double deformation and in
the product of the two cones. The two strict fibres factor through both
embeddings, with their usual maps from base change of the normal cone. -/
theorem regularSpecialization_commonZero {R : Type} [CommRing R] (I J : Ideal R) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    let B := doubleExtRees I J
    let L : Ideal B := Ideal.span {u I J, v I J}
    let l := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))
    let t : Spec (.of (B ⧸ L)) ⟶ Spec (.of (I.AssociatedGraded ⊗[R] J.AssociatedGraded)) := Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom)
    let a : Spec (.of (I.map (algebraMap R J.AssociatedGraded)).AssociatedGraded) ⟶ Spec (.of (B ⧸ L)) := Spec.map (CommRingCat.ofHom (toRightAssocGradedLift I J))
    let b : Spec (.of (J.map (algebraMap R I.AssociatedGraded)).AssociatedGraded) ⟶ Spec (.of (B ⧸ L)) := Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift I J))
    IsClosedImmersion l ∧ IsClosedImmersion t ∧ IsClosedImmersion a ∧ IsClosedImmersion b ∧
      (∀ y : Spec (.of B), y ∈ Set.range l ↔ u I J ∈ y.asIdeal ∧ v I J ∈ y.asIdeal) ∧
      a ≫ l = Spec.map (CommRingCat.ofHom (toRightAssocGraded I J)) ∧
      b ≫ l = Spec.map (CommRingCat.ofHom (toLeftAssocGraded I J)) ∧
      a ≫ t = Spec.map (CommRingCat.ofHom
        ((normalConeBaseChangeAlgebra J.AssociatedGraded I).toRingHom.comp
          (Algebra.TensorProduct.comm R I.AssociatedGraded J.AssociatedGraded).toRingHom)) ∧
      b ≫ t = Spec.map (CommRingCat.ofHom (normalConeBaseChangeAlgebra I.AssociatedGraded J).toRingHom) := by
  intro B L l t a b
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  let : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  have ha : Function.Surjective (toRightAssocGradedLift I J) := by
    apply Function.Surjective.of_comp (g := (tensorToQuot I J).toRingHom)
    change Function.Surjective ((toRightAssocGradedLift I J).comp (tensorToQuot I J).toRingHom)
    rw [toRightAssocGradedLift_comp_tensorToQuot]
    exact (normalConeBaseChangeSurjective J.AssociatedGraded I).comp
      (Algebra.TensorProduct.comm R I.AssociatedGraded J.AssociatedGraded).surjective
  have hb : Function.Surjective (toLeftAssocGradedLift I J) := by
    apply Function.Surjective.of_comp (g := (tensorToQuot I J).toRingHom)
    change Function.Surjective ((toLeftAssocGradedLift I J).comp (tensorToQuot I J).toRingHom)
    rw [toLeftAssocGradedLift_comp_tensorToQuot]
    exact normalConeBaseChangeSurjective I.AssociatedGraded J
  refine ⟨IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective,
    IsClosedImmersion.spec_of_surjective _ (tensorToQuot_surjective I J),
    IsClosedImmersion.spec_of_surjective _ ha, IsClosedImmersion.spec_of_surjective _ hb,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    change (show PrimeSpectrum B from y) ∈ Set.range (PrimeSpectrum.comap (S := (↥B ⧸ L)) (Ideal.Quotient.mk L)) ↔ _
    rw [range_comap_of_surjective (↥B ⧸ L) (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    change L ≤ y.asIdeal ↔ _
    rw [show L = Ideal.span {u I J, v I J} from rfl, Ideal.span_le]
    exact Set.insert_subset_iff.trans (and_congr_right fun _ => Set.singleton_subset_iff)
  · unfold a l
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom
      (RingHom.ext fun x => toRightAssocGradedLift_mk I J x))
  · unfold b l
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom
      (RingHom.ext fun x => toLeftAssocGradedLift_mk I J x))
  · unfold a t
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, toRightAssocGradedLift_comp_tensorToQuot]
  · unfold b t
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, toLeftAssocGradedLift_comp_tensorToQuot]

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Pi
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Hironaka.Scheme.BlowUp.InverseImage
import Mathlib.Logic.Equiv.PartialEquiv

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u v

public section

/-- Ideals in the tensor product of finite product algebras are determined by
all their images under pairs of coordinate projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity.compatible_product_ideal.tensor_coordinate_ideal_detection"]
theorem tensor_coordinate_ideal_detection
    {ι : Type u} [Finite ι] {A : Type v} [CommRing A]
    (B : ι → Type v) [hB : ∀ i, CommRing (B i)] [hA : ∀ i, Algebra A (B i)]
    (J K : Ideal ((∀ i, B i) ⊗[A] (∀ i, B i)))
    (hcoords : ∀ i j,
      Ideal.map (Algebra.TensorProduct.map (Pi.evalAlgHom A B i) (Pi.evalAlgHom A B j)) J =
        Ideal.map (Algebra.TensorProduct.map (Pi.evalAlgHom A B i) (Pi.evalAlgHom A B j)) K) :
    J = K := by
  classical
  let := Fintype.ofFinite ι
  let e : ((∀ i, B i) ⊗[A] (∀ i, B i)) ≃ₐ[A] ∀ j i, B i ⊗[A] B j :=
    (Algebra.TensorProduct.piRight A A (∀ i, B i) B).trans
      (AlgEquiv.piCongrRight fun j =>
        (Algebra.TensorProduct.comm A (∀ i, B i) (B j)).trans
          ((Algebra.TensorProduct.piRight A A (B j) B).trans
            (AlgEquiv.piCongrRight fun i => Algebra.TensorProduct.comm A (B j) (B i))))
  have hmap : Ideal.map e.toRingHom J = Ideal.map e.toRingHom K := by
    apply Ideal.piOrderIso.injective
    funext j
    apply Ideal.piOrderIso.injective
    funext i
    change Ideal.map (Pi.evalRingHom (fun i => B i ⊗[A] B j) i)
        (Ideal.map (Pi.evalRingHom (fun j => ∀ i, B i ⊗[A] B j) j)
          (Ideal.map e.toRingHom J)) =
      Ideal.map (Pi.evalRingHom (fun i => B i ⊗[A] B j) i)
        (Ideal.map (Pi.evalRingHom (fun j => ∀ i, B i ⊗[A] B j) j)
          (Ideal.map e.toRingHom K))
    simp only [Ideal.map_map]
    have hproj :
        (Pi.evalRingHom (fun i => B i ⊗[A] B j) i).comp
            ((Pi.evalRingHom (fun j => ∀ i, B i ⊗[A] B j) j).comp e.toRingHom) =
          (Algebra.TensorProduct.map (Pi.evalAlgHom A B i)
            (Pi.evalAlgHom A B j)).toRingHom := by
      apply RingHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [e, RingHom.comp_apply]
      | add x y hx hy => simp_all
    rw [hproj]
    exact hcoords i j
  have hcancel := congrArg (Ideal.map e.symm.toRingHom) hmap
  change Ideal.map e.toRingEquiv.symm.toRingHom (Ideal.map e.toRingEquiv.toRingHom J) =
    Ideal.map e.toRingEquiv.symm.toRingHom (Ideal.map e.toRingEquiv.toRingHom K) at hcancel
  simpa only [RingEquiv.toRingHom_eq_coe, Ideal.map_of_equiv] using hcancel

/-- Agreement of the ideal sheaves on the actual pairwise affine fibre products
makes their product coordinate ideal satisfy tensor-square descent. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity.compatible_product_ideal"]
theorem compatible_product_ideal
    {ι : Type u} [Finite ι] {A : Type v} [CommRing A]
    (B : ι → Type v) [hB : ∀ i, CommRing (B i)] [hA : ∀ i, Algebra A (B i)]
    (J : ∀ i, (Spec (.of (B i))).IdealSheafData)
    (I : ∀ i, Ideal (B i))
    (hcoord : ∀ i, specIdealSheaf (I i) = J i)
    (hcompat : ∀ i j,
      (J i).comap
          (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (B i))))
            (Spec.map (CommRingCat.ofHom (algebraMap A (B j))))) =
        (J j).comap
          (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A (B i))))
            (Spec.map (CommRingCat.ofHom (algebraMap A (B j)))))) :
    Ideal.map
        (Algebra.TensorProduct.includeLeft : (∀ i, B i) →ₐ[A] (∀ i, B i) ⊗[A] (∀ i, B i))
        (Ideal.pi I) =
      Ideal.map
        (Algebra.TensorProduct.includeRight : (∀ i, B i) →ₐ[A] (∀ i, B i) ⊗[A] (∀ i, B i))
        (Ideal.pi I) ∧
      ∀ i, Ideal.map (Pi.evalRingHom B i) (Ideal.pi I) = I i := by
  have halg : ∀ i j,
      Ideal.map (Algebra.TensorProduct.includeLeft : B i →ₐ[A] B i ⊗[A] B j) (I i) =
        Ideal.map (Algebra.TensorProduct.includeRight : B j →ₐ[A] B i ⊗[A] B j) (I j) := by
    intro i j
    have hs := congrArg
      (fun L => L.comap (pullbackSpecIso A (B i) (B j)).inv) (hcompat i j)
    rw [← hcoord i, ← hcoord j] at hs
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd] at hs
    have hleft := Scheme.IdealSheafData.comap_ofIdealTop_Spec_map
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        B i →+* B i ⊗[A] B j)) (I i)
    have hright := Scheme.IdealSheafData.comap_ofIdealTop_Spec_map
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B j →ₐ[A] B i ⊗[A] B j).toRingHom) (I j)
    change (specIdealSheaf (I i)).comap _ = (specIdealSheaf (I j)).comap _ at hs
    have hs' := hleft.symm.trans (hs.trans hright)
    have hinj : Function.Injective
        (Scheme.IdealSheafData.ofIdealTop (X := Spec (.of (B i ⊗[A] B j)))) :=
      Scheme.IdealSheafData.equivOfIsAffine.symm.injective
    have hi := hinj hs'
    let e := (Scheme.ΓSpecIso (.of (B i ⊗[A] B j))).symm.commRingCatIsoToRingEquiv
    have he : (Scheme.ΓSpecIso (.of (B i ⊗[A] B j))).inv.hom =
        (e : (B i ⊗[A] B j) →+* _) := rfl
    rw [he, Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv] at hi
    exact Ideal.comap_injective_of_surjective _ e.symm.surjective hi
  constructor
  · apply tensor_coordinate_ideal_detection B
    intro i j
    change Ideal.map (Algebra.TensorProduct.map (Pi.evalAlgHom A B i)
        (Pi.evalAlgHom A B j)).toRingHom
        (Ideal.map Algebra.TensorProduct.includeLeft.toRingHom (Ideal.pi I)) =
      Ideal.map (Algebra.TensorProduct.map (Pi.evalAlgHom A B i)
        (Pi.evalAlgHom A B j)).toRingHom
        (Ideal.map Algebra.TensorProduct.includeRight.toRingHom (Ideal.pi I))
    rw [Ideal.map_map, Ideal.map_map]
    have hleft :
        (Algebra.TensorProduct.map (Pi.evalAlgHom A B i) (Pi.evalAlgHom A B j)).toRingHom.comp
            (Algebra.TensorProduct.includeLeft : (∀ i, B i) →ₐ[A]
              (∀ i, B i) ⊗[A] (∀ i, B i)).toRingHom =
          (Algebra.TensorProduct.includeLeft : B i →ₐ[A] B i ⊗[A] B j).toRingHom.comp
            (Pi.evalRingHom B i) := by
      ext x
      simp
    have hright :
        (Algebra.TensorProduct.map (Pi.evalAlgHom A B i) (Pi.evalAlgHom A B j)).toRingHom.comp
            (Algebra.TensorProduct.includeRight : (∀ i, B i) →ₐ[A]
              (∀ i, B i) ⊗[A] (∀ i, B i)).toRingHom =
          (Algebra.TensorProduct.includeRight : B j →ₐ[A] B i ⊗[A] B j).toRingHom.comp
            (Pi.evalRingHom B j) := by
      ext x
      simp
    rw [hleft, hright, ← Ideal.map_map, ← Ideal.map_map]
    change Ideal.map _ (Ideal.map (Pi.evalRingHom B i) (Ideal.pi I)) =
      Ideal.map _ (Ideal.map (Pi.evalRingHom B j) (Ideal.pi I))
    rw [Ideal.map_evalRingHom_pi i, Ideal.map_evalRingHom_pi j]
    exact halg i j
  · intro i
    exact Ideal.map_evalRingHom_pi i

end

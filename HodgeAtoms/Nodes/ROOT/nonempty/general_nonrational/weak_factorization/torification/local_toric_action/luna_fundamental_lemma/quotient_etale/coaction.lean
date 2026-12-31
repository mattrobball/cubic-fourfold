module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

universe u

/-- An action of the diagonalizable group `D(M)` on an affine scheme `Spec A` over `K` is given by
a coaction `θ : A → K[M] ⊗ A`: on points with values in `C`, the character `χ` moves the point `x`
to the point `(χ ⊗ x) ∘ θ`. -/
theorem exists_coaction_of_modObj (K : Type u) [Field K] (M : FGCommGrpCat.{u})
    (V : Over (Spec (CommRingCat.of K))) [ModObj (groupScheme K M).X V]
    (A : Type u) [CommRing A] [Algebra K A]
    (e : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ≅ V) :
    ∃ θ : A →ₐ[K] MonoidAlgebra K M ⊗[K] A,
      ∀ (C : Type u) [CommRing C] [Algebra K C]
        (g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X)
        (x : A →ₐ[K] C),
        g • ((Spec.map (CommRingCat.ofHom x.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ e.hom) =
          (Spec.map (CommRingCat.ofHom
            ((Algebra.TensorProduct.productMap (MonoidAlgebra.lift K C M
              ((Units.coeHom C).comp (schemePointsMulEquiv (R := K) (A := C) M g))) x).comp
                θ).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ e.hom := by
  have hpt : ∀ (C : Type u) [CommRing C] [Algebra K C]
      (f : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V),
      ∃ y : A →ₐ[K] C,
        f = (Spec.map (CommRingCat.ofHom y.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ e.hom := by
    intro C _ _ f
    let φ : CommRingCat.of A ⟶ CommRingCat.of C := Spec.preimage (f ≫ e.inv).left
    have hφ : Spec.map φ = (f ≫ e.inv).left := Spec.map_preimage _
    have hbase : CommRingCat.ofHom (algebraMap K A) ≫ φ = CommRingCat.ofHom (algebraMap K C) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ]
      exact Over.w (f ≫ e.inv)
    refine ⟨{ φ.hom with commutes' := fun k => ConcreteCategory.congr_hom hbase k }, ?_⟩
    rw [← Iso.comp_inv_eq]
    apply Over.OverMorphism.ext
    exact hφ.symm
  have hsurj : ∀ (C : Type u) [CommRing C] [Algebra K C] (χ : M →* Cˣ),
      ∃ g : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X,
        schemePointsMulEquiv (R := K) (A := C) M g = χ :=
    fun C _ _ χ => (schemePointsMulEquiv (R := K) (A := C) M).surjective χ
  let C0 := MonoidAlgebra K M ⊗[K] A
  let inl : MonoidAlgebra K M →ₐ[K] C0 := Algebra.TensorProduct.includeLeft
  let inr : A →ₐ[K] C0 := Algebra.TensorProduct.includeRight
  let χ₀ : M →* C0ˣ :=
    (Units.map inl.toRingHom.toMonoidHom).comp (MonoidAlgebra.of K M).toHomUnits
  obtain ⟨g₀, hg₀⟩ := hsurj C0 χ₀
  obtain ⟨θ, hθ⟩ := hpt C0
    (g₀ • ((Spec.map (CommRingCat.ofHom inr.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ e.hom))
  refine ⟨θ, fun C _ _ g x => ?_⟩
  let χ := schemePointsMulEquiv (R := K) (A := C) M g
  let φ : C0 →ₐ[K] C := Algebra.TensorProduct.productMap
    (MonoidAlgebra.lift K C M ((Units.coeHom C).comp χ)) x
  let s := (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of K))
  have hg : s ≫ g₀ = g := by
    apply (schemePointsMulEquiv (R := K) (A := C) M).injective
    refine (schemePointsMulEquiv_mapValue M φ g₀).trans ?_
    rw [hg₀]
    ext m
    have h1 : φ (MonoidAlgebra.of K M m ⊗ₜ[K] 1) = (χ m : C) := by
      change Algebra.TensorProduct.productMap
        (MonoidAlgebra.lift K C M ((Units.coeHom C).comp χ)) x (MonoidAlgebra.single m 1 ⊗ₜ[K] 1) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one,
        MonoidAlgebra.lift_single, one_smul]
      rfl
    exact h1
  have hcomp : ∀ y : A →ₐ[K] C0,
      s ≫ (Spec.map (CommRingCat.ofHom y.toRingHom)).asOver (Spec (CommRingCat.of K)) =
        (Spec.map (CommRingCat.ofHom (φ.comp y).toRingHom)).asOver (Spec (CommRingCat.of K)) := by
    intro y
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have hx : φ.comp inr = x := Algebra.TensorProduct.productMap_right _ _
  have h := congrArg (s ≫ ·) hθ
  simp only [ModObj.comp_smul] at h
  rw [← Category.assoc, ← Category.assoc, hcomp, hcomp, hg, hx] at h
  exact h

end HodgeAtoms

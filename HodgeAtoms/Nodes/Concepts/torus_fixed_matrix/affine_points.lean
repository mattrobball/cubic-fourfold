module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

universe u

namespace HodgeAtoms

variable {I A R R' : Type u} [CommRing A] [CommRing R] [CommRing R']

local notation "G" => Multiplicative (I →₀ ℤ)

/-- The split torus over the spectrum of a ring, as the spectrum of the group algebra of its
character lattice. -/
abbrev torusSpec (A I : Type u) [CommRing A] : Grp (Over (Spec (CommRingCat.of A))) :=
  Grp.mk ((Spec (CommRingCat.of (MonoidAlgebra A (Multiplicative (I →₀ ℤ))))).asOver
    (Spec (CommRingCat.of A)))

/-- The point of the split torus over an affine test scheme given by a homomorphism from its
coordinate ring. -/
def torusPoint (f : A →+* R) (χ : MonoidAlgebra A G →+* R)
    (h : χ.comp (algebraMap A (MonoidAlgebra A G)) = f) :
    Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ (torusSpec A I).X :=
  Over.homMk (Spec.map (CommRingCat.ofHom χ)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A G))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    rfl)

theorem torusPoint_left (f : A →+* R) (χ : MonoidAlgebra A G →+* R)
    (h : χ.comp (algebraMap A (MonoidAlgebra A G)) = f) :
    (torusPoint f χ h).left = Spec.map (CommRingCat.ofHom χ) := by
  rfl

/-- A map of affine test schemes. -/
def affineTestMap (f : A →+* R) (f' : A →+* R') (k : R →+* R') (hk : k.comp f = f') :
    Over.mk (Spec.map (CommRingCat.ofHom f')) ⟶ Over.mk (Spec.map (CommRingCat.ofHom f)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom k)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hk])

theorem affineTestMap_left (f : A →+* R) (f' : A →+* R') (k : R →+* R') (hk : k.comp f = f') :
    (affineTestMap f f' k hk).left = Spec.map (CommRingCat.ofHom k) := by
  rfl

/-- Restriction of a point composes the corresponding ring homomorphisms. -/
theorem affineTestMap_comp_torusPoint (f : A →+* R) (f' : A →+* R') (k : R →+* R')
    (hk : k.comp f = f') (χ : MonoidAlgebra A G →+* R) (h) (χ' : MonoidAlgebra A G →+* R') (h')
    (hχ : k.comp χ = χ') :
    affineTestMap f f' k hk ≫ torusPoint f χ h = torusPoint f' χ' h' := by
  subst hχ
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- Every point over an affine test scheme comes from a ring homomorphism. -/
theorem exists_torusPoint (f : A →+* R)
    (a : Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ (torusSpec A I).X) :
    ∃ χ h, a = torusPoint f χ h := by
  let c : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MonoidAlgebra A G)) := a.left
  have hc : Spec.map (Spec.preimage c) = c := Spec.map_preimage c
  have hw : c ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MonoidAlgebra A G))) =
      Spec.map (CommRingCat.ofHom f) := Over.w a
  refine ⟨(Spec.preimage c).hom, ?_, Over.OverMorphism.ext hc.symm⟩
  rw [← hc, ← Spec.map_comp] at hw
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hw)

/-- The product of two points is the point multiplying the values of characters. -/
theorem torusPoint_mul_iff (f : A →+* R) (χ₁ χ₂ χ₃ : MonoidAlgebra A G →+* R) (h₁ h₂ h₃) :
    torusPoint f χ₁ h₁ * torusPoint f χ₂ h₂ = torusPoint f χ₃ h₃ ↔
      ∀ g : G, χ₃ (MonoidAlgebra.single g 1) =
        χ₁ (MonoidAlgebra.single g 1) * χ₂ (MonoidAlgebra.single g 1) := by
  letI : Algebra A R := f.toAlgebra
  let alg (χ : MonoidAlgebra A G →+* R) (hχ : χ.comp (algebraMap A (MonoidAlgebra A G)) = f) :
      MonoidAlgebra A G →ₐ[A] R := { χ with commutes' := fun r => RingHom.congr_fun hχ r }
  let p := WithConv.toConv (alg χ₁ h₁) * WithConv.toConv (alg χ₂ h₂)
  have hp (g : G) : p.ofConv (MonoidAlgebra.single g 1) =
      χ₁ (MonoidAlgebra.single g 1) * χ₂ (MonoidAlgebra.single g 1) := by
    refine (AlgHom.convMul_apply _ _ _).trans ?_
    rw [MonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul,
      MonoidAlgebra.lsingle_apply, Algebra.TensorProduct.lift_tmul]
    rfl
  have he : torusPoint f χ₁ h₁ * torusPoint f χ₂ h₂ = torusPoint f χ₃ h₃ ↔
      p = WithConv.toConv (alg χ₃ h₃) := by
    rw [← (Spec.mapMulEquiv (R := A) (S := MonoidAlgebra A G) (T := R)).injective.eq_iff, map_mul]
    exact Iff.rfl
  rw [he]
  constructor
  · intro h g
    rw [← hp, h]
    rfl
  · intro h
    apply WithConv.ofConv_injective
    refine MonoidAlgebra.algHom_ext (fun g => (hp g).trans (h g).symm) <| AlgHom.ext fun r =>
      (p.ofConv.commutes r).trans ((alg χ₃ h₃).commutes r).symm

/-- The unit point is given by the augmentation. -/
theorem torusPoint_one (f : A →+* R) (h) :
    torusPoint (I := I) f (f.comp (MonoidAlgebra.augmentation A G)) h = 1 := by
  have h1 := (torusPoint_mul_iff f (f.comp (MonoidAlgebra.augmentation A G))
    (f.comp (MonoidAlgebra.augmentation A G)) (f.comp (MonoidAlgebra.augmentation A G)) h h h).mpr
    (fun g => by simp [MonoidAlgebra.augmentation_single])
  let _ : Group (Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ (torusSpec A I).X) := Hom.group
  exact mul_left_cancel (h1.trans (mul_one _).symm)

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.weight_support
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Translations by the points of a torus

A complex point of a torus acts on every scheme with an action of the torus. On the torus this is
the translation given by the corresponding automorphism of the group algebra.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)

local notation "𝐃[" G "]" => Scheme.asOver (Spec (CommRingCat.of (MonoidAlgebra ℂ G))) 𝐒

namespace HodgeAtoms

/-- The convolution product of two points of a torus is given by the product of the values of the
characters. -/
private theorem convMul_single {G A : Type} [CommGroup G] [CommRing A] [Algebra ℂ A]
    (f g : WithConv (MonoidAlgebra ℂ G →ₐ[ℂ] A)) (m : G) :
    (f * g).ofConv (MonoidAlgebra.single m 1) =
      f.ofConv (MonoidAlgebra.single m 1) * g.ofConv (MonoidAlgebra.single m 1) := by
  refine (AlgHom.convMul_apply f g _).trans ?_
  rw [MonoidAlgebra.comul_single]
  simp

/-- The complex points of the spectrum of a group algebra, as morphisms over the base. -/
private noncomputable def torusPt {G : Type} [CommGroup G] (t : G →* ℂˣ) :
    Scheme.asOver (Spec (CommRingCat.of ℂ)) 𝐒 ⟶ 𝐃[G] :=
  Spec.mapMulEquiv (WithConv.toConv (MonoidAlgebra.lift ℂ ℂ G ((Units.coeHom ℂ).comp t)))

private theorem torusPt_mul {G : Type} [CommGroup G] (s t : G →* ℂˣ) :
    torusPt (s * t) = torusPt s * torusPt t := by
  rw [torusPt, torusPt, torusPt, ← map_mul]
  congr 1
  apply WithConv.ofConv_injective
  apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
  intro m
  rw [convMul_single]
  simp [MonoidAlgebra.lift_single]

/-- The structure morphism of a scheme over the base, as a morphism to the base. -/
private noncomputable def toBasePt (X : Over 𝐒) : X ⟶ Scheme.asOver (Spec (CommRingCat.of ℂ)) 𝐒 :=
  Over.homMk X.hom (by
    show X.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = X.hom
    exact (congrArg (X.hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))

private theorem comp_toBasePt {X Y : Over 𝐒} (f : X ⟶ Y) : f ≫ toBasePt Y = toBasePt X :=
  Over.OverMorphism.ext (Over.w f)

/-- Translation by a complex point on the spectrum of a group algebra. -/
private theorem toBasePt_torusPt_mul_id {G : Type} [CommGroup G] (t : G →* ℂˣ) :
    (toBasePt 𝐃[G] ≫ torusPt t) * 𝟙 𝐃[G] =
      Over.homMk (Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom)) (by
        show _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (torusTwist t).comp_algebraMap)) := by
  have h1 : toBasePt 𝐃[G] ≫ torusPt t = Spec.mapMulEquiv (WithConv.toConv
      ((Algebra.ofId ℂ (MonoidAlgebra ℂ G)).comp
        (MonoidAlgebra.lift ℂ ℂ G ((Units.coeHom ℂ).comp t)))) := by
    apply Over.OverMorphism.ext
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have h2 : 𝟙 𝐃[G] = Spec.mapMulEquiv (WithConv.toConv (AlgHom.id ℂ (MonoidAlgebra ℂ G))) :=
    Over.OverMorphism.ext (Spec.map_id _).symm
  rw [h1, h2, ← map_mul]
  apply Over.OverMorphism.ext
  refine congrArg (fun k : MonoidAlgebra ℂ G →ₐ[ℂ] MonoidAlgebra ℂ G =>
    Spec.map (CommRingCat.ofHom k.toRingHom)) ?_
  apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
  intro m
  rw [torusTwist_single]
  refine (convMul_single _ _ m).trans ?_
  show algebraMap ℂ (MonoidAlgebra ℂ G) (MonoidAlgebra.lift ℂ ℂ G ((Units.coeHom ℂ).comp t)
    (MonoidAlgebra.single m 1)) * MonoidAlgebra.single m 1 = _
  rw [MonoidAlgebra.lift_single, ← Algebra.smul_def, MonoidAlgebra.smul_single, one_smul]
  simp

/-- The complex points of a torus act on every scheme with an action of the torus. If the scheme
contains the torus equivariantly, then this action extends the translations of the torus. -/
theorem exists_torus_translations {G : Type} [CommGroup G] (X : Over 𝐒) [ModObj 𝐃[G] X]
    (j : 𝐃[G] ⟶ X) (hj : (𝐃[G] ◁ j) ≫ (γ[𝐃[G], X] : 𝐃[G] ⊗ X ⟶ X) = μ[𝐃[G]] ≫ j) :
    ∃ τ : (G →* ℂˣ) →* Aut X.left, ∀ t,
      Spec.map (CommRingCat.ofHom (torusTwist t).toRingHom) ≫ j.left =
        j.left ≫ (τ t).asIso.hom := by
  let c : 𝟙_ (Over 𝐒) ⟶ Scheme.asOver (Spec (CommRingCat.of ℂ)) 𝐒 := toBasePt _
  let τ₀ : (G →* ℂˣ) →* Aut X := MonoidHom.mk' (fun t => Aut.of (TauCeti.translation X
    (c ≫ torusPt t))) (fun s t => by
      rw [torusPt_mul, MonObj.comp_mul, TauCeti.translation_mul]
      rfl)
  refine ⟨((Over.forget 𝐒).mapAut X).comp τ₀, fun t => ?_⟩
  have h1 : ∀ (a b : 𝐃[G] ⟶ 𝐃[G]), a • (b ≫ j) = (a * b) ≫ j := by
    intro a b
    rw [Hom.smul_def, Hom.mul_def, Category.assoc, ← hj, ← lift_whiskerLeft,
      Category.assoc]
  have h2 : j ≫ (TauCeti.translation X (c ≫ torusPt t)).hom =
      ((toBasePt 𝐃[G] ≫ torusPt t) * 𝟙 𝐃[G]) ≫ j := by
    rw [TauCeti.comp_translation_hom, ← h1, Category.id_comp, ← Category.assoc, comp_toBasePt]
  rw [toBasePt_torusPt_mul_id] at h2
  exact (congrArg (fun k => k.left) h2).symm

end HodgeAtoms

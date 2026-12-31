module

public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatObstructionBaseChangeCotangentModel
import StacksFrontier.Cotangent.SheavesOfRings.SectionsCotangentComparison
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.epi_homology_map

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Stacks.CommAlgCat
open scoped TensorProduct

universe u v

/-- The cross-universe ring equivalence between stages of `standardTower` induced by
(arbitrary) ring equivalences `ρA : A₁ ≃+* A₂` and `ρB : B₁ ≃+* B₂`; no compatibility
hypothesis relating `ρA` and `ρB` is carried by the definition. -/
private def standardTowerEquiv
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) :
    (n : ℕ) → standardTower.{u, u} A₁ B₁ n ≃+* standardTower.{v, v} A₂ B₂ n
  | 0 => ρB
  | n + 1 =>
      (MvPolynomial.mapEquiv _ ρA).trans
        (MvPolynomial.renameEquiv A₂ (standardTowerEquiv ρA ρB n).toEquiv).toRingEquiv

private theorem standardTowerEquiv_standardTowerX
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) (n : ℕ) (q : standardTower.{u, u} A₁ B₁ n) :
    standardTowerEquiv ρA ρB (n + 1) (standardTowerX.{u, u} A₁ B₁ n q) =
      standardTowerX.{v, v} A₂ B₂ n (standardTowerEquiv ρA ρB n q) := by
  change (MvPolynomial.renameEquiv A₂ (standardTowerEquiv ρA ρB n).toEquiv)
    ((MvPolynomial.mapEquiv _ ρA) (MvPolynomial.X q)) = _
  rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_X, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  rfl

private theorem standardTowerEquiv_symm_eq
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) :
    ∀ (n : ℕ) (p : standardTower.{v, v} A₂ B₂ n),
      (standardTowerEquiv ρA ρB n).symm p = standardTowerEquiv ρA.symm ρB.symm n p
  | 0, _ => rfl
  | n + 1, p => by
      apply (standardTowerEquiv ρA ρB (n + 1)).injective
      rw [RingEquiv.apply_symm_apply]
      have hhom : RingHom.id (MvPolynomial (standardTower.{v, v} A₂ B₂ n) A₂) =
          (standardTowerEquiv ρA ρB (n + 1)).toRingHom.comp
            (standardTowerEquiv ρA.symm ρB.symm (n + 1)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change MvPolynomial.C a =
            standardTowerEquiv ρA ρB (n + 1)
              (standardTowerEquiv ρA.symm ρB.symm (n + 1) (MvPolynomial.C a))
          have h1 : standardTowerEquiv ρA.symm ρB.symm (n + 1) (MvPolynomial.C a) =
              MvPolynomial.C (ρA.symm a) := by
            change (MvPolynomial.renameEquiv A₁ (standardTowerEquiv ρA.symm ρB.symm n).toEquiv)
              ((MvPolynomial.mapEquiv _ ρA.symm) (MvPolynomial.C a)) = _
            rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_C]
            rfl
          have h2 : standardTowerEquiv ρA ρB (n + 1) (MvPolynomial.C (ρA.symm a)) =
              MvPolynomial.C (ρA (ρA.symm a)) := by
            change (MvPolynomial.renameEquiv A₂ (standardTowerEquiv ρA ρB n).toEquiv)
              ((MvPolynomial.mapEquiv _ ρA) (MvPolynomial.C (ρA.symm a))) = _
            rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_C]
            rfl
          rw [h1, h2, RingEquiv.apply_symm_apply]
        · intro q
          let q' : standardTower.{v, v} A₂ B₂ n := q
          change standardTowerX.{v, v} A₂ B₂ n q' =
            standardTowerEquiv ρA ρB (n + 1) (standardTowerEquiv ρA.symm ρB.symm (n + 1)
              (standardTowerX.{v, v} A₂ B₂ n q'))
          rw [standardTowerEquiv_standardTowerX, standardTowerEquiv_standardTowerX,
            ← standardTowerEquiv_symm_eq ρA ρB n q', RingEquiv.apply_symm_apply]
      exact DFunLike.congr_fun hhom p

private theorem standardTowerEquiv_algebraMap
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) :
    ∀ (n : ℕ) (a : A₁),
      standardTowerEquiv ρA ρB n (algebraMap A₁ (standardTower.{u, u} A₁ B₁ n) a) =
        algebraMap A₂ (standardTower.{v, v} A₂ B₂ n) (ρA a)
  | 0, a => hAB a
  | n + 1, a => by
      rw [standardTower_algebraMap_succ, standardTower_algebraMap_succ]
      change (MvPolynomial.renameEquiv A₂ (standardTowerEquiv ρA ρB n).toEquiv)
        ((MvPolynomial.mapEquiv _ ρA) (MvPolynomial.C a)) = MvPolynomial.C (ρA a)
      rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_C]
      rfl

private theorem standardTowerEquiv_commutes_of_X
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a))
    {m n : ℕ}
    (f : standardTower.{u, u} A₁ B₁ (n + 1) ⟶ standardTower.{u, u} A₁ B₁ m)
    (f' : standardTower.{v, v} A₂ B₂ (n + 1) ⟶ standardTower.{v, v} A₂ B₂ m)
    (hX : ∀ q : standardTower.{u, u} A₁ B₁ n,
      standardTowerEquiv ρA ρB m (f (standardTowerX.{u, u} A₁ B₁ n q)) =
        f' (standardTowerEquiv ρA ρB (n + 1) (standardTowerX.{u, u} A₁ B₁ n q)))
    (p : standardTower.{u, u} A₁ B₁ (n + 1)) :
    standardTowerEquiv ρA ρB m (f p) = f' (standardTowerEquiv ρA ρB (n + 1) p) :=
  DFunLike.congr_fun (standardTower_succ_hom_ext.{u, u} A₁ B₁ n
    (f := (standardTowerEquiv ρA ρB m).toRingHom.comp f.hom.toRingHom)
    (g := f'.hom.toRingHom.comp (standardTowerEquiv ρA ρB (n + 1)).toRingHom)
    (fun a => by
      simp only [RingHom.coe_comp, Function.comp_apply, hom_toRingHom_apply,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [f.hom.commutes a, standardTowerEquiv_algebraMap ρA ρB hAB,
        standardTowerEquiv_algebraMap ρA ρB hAB, f'.hom.commutes])
    hX) p

private theorem standardTowerEquiv_face
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) :
    ∀ (n : ℕ) (j : Fin (n + 1)) (p : standardTower.{u, u} A₁ B₁ (n + 1)),
      standardTowerEquiv ρA ρB n (standardTowerFace.{u, u} A₁ B₁ n j p) =
        standardTowerFace.{v, v} A₂ B₂ n j (standardTowerEquiv ρA ρB (n + 1) p)
  | 0, j, p => by
      rw [Fin.eq_zero j]
      refine standardTowerEquiv_commutes_of_X ρA ρB hAB _ _ (fun q => ?_) p
      simp [standardTowerFace_zero_standardTowerX, standardTowerEquiv_standardTowerX]
  | n + 1, j, p => by
      induction j using Fin.cases with
      | zero =>
        refine standardTowerEquiv_commutes_of_X ρA ρB hAB _ _ (fun q => ?_) p
        simp [standardTowerFace_zero_standardTowerX, standardTowerEquiv_standardTowerX]
      | succ i =>
        rw [standardTowerFace_succ, standardTowerFace_succ]
        refine standardTowerEquiv_commutes_of_X ρA ρB hAB _ _ (fun q => ?_) p
        have h1 : (polynomialComonad.{u, u} A₁).toFunctor.map (standardTowerFace.{u, u} A₁ B₁ n i)
            (standardTowerX.{u, u} A₁ B₁ (n + 1) q) =
            standardTowerX.{u, u} A₁ B₁ n (standardTowerFace.{u, u} A₁ B₁ n i q) :=
          polynomialComonad_map_standardTowerX.{u, u} A₁ B₁ (standardTowerFace.{u, u} A₁ B₁ n i) q
        have h2 : (polynomialComonad.{v, v} A₂).toFunctor.map (standardTowerFace.{v, v} A₂ B₂ n i)
            (standardTowerX.{v, v} A₂ B₂ (n + 1) (standardTowerEquiv ρA ρB (n + 1) q)) =
            standardTowerX.{v, v} A₂ B₂ n
              (standardTowerFace.{v, v} A₂ B₂ n i (standardTowerEquiv ρA ρB (n + 1) q)) :=
          polynomialComonad_map_standardTowerX.{v, v} A₂ B₂ (standardTowerFace.{v, v} A₂ B₂ n i) _
        rw [standardTowerEquiv_standardTowerX]
        exact (congrArg (standardTowerEquiv ρA ρB (n + 1)) h1).trans
          ((standardTowerEquiv_standardTowerX ρA ρB n _).trans
            ((congrArg (standardTowerX.{v, v} A₂ B₂ n)
              (standardTowerEquiv_face ρA ρB hAB n i q)).trans h2.symm))

private def standardResolutionEquiv
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) (n : ℕ) :
    (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n)) ≃+*
      (standardResolution.{v, v} A₂ B₂).left.obj (op (SimplexCategory.mk n)) :=
  { toFun := fun p =>
      eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n).symm
        (standardTowerEquiv ρA ρB (n + 1)
          (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n) p))
    invFun := fun p =>
      eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n).symm
        ((standardTowerEquiv ρA ρB (n + 1)).symm
          (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n) p))
    left_inv := fun p => by
      dsimp only
      rw [eqToHom_eqToHom_apply, RingEquiv.symm_apply_apply, eqToHom_eqToHom_apply]
    right_inv := fun p => by
      dsimp only
      rw [eqToHom_eqToHom_apply, RingEquiv.apply_symm_apply, eqToHom_eqToHom_apply]
    map_mul' := fun x y => by simp only [map_mul]
    map_add' := fun x y => by simp only [map_add] }

private theorem standardResolutionEquiv_symm_eq
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) (n : ℕ)
    (p : (standardResolution.{v, v} A₂ B₂).left.obj (op (SimplexCategory.mk n))) :
    (standardResolutionEquiv ρA ρB n).symm p = standardResolutionEquiv ρA.symm ρB.symm n p := by
  change eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n).symm
      ((standardTowerEquiv ρA ρB (n + 1)).symm
        (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n) p)) =
    eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n).symm
      (standardTowerEquiv ρA.symm ρB.symm (n + 1)
        (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n) p))
  rw [standardTowerEquiv_symm_eq]

private theorem standardResolutionEquiv_algebraMap
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (n : ℕ) (a : A₁) :
    standardResolutionEquiv ρA ρB n
        (algebraMap A₁ ((standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n))) a) =
      algebraMap A₂ ((standardResolution.{v, v} A₂ B₂).left.obj (op (SimplexCategory.mk n))) (ρA a) := by
  change eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n).symm
      (standardTowerEquiv ρA ρB (n + 1)
        (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n)
          (algebraMap A₁ _ a))) = _
  rw [(eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n)).hom.commutes a,
    standardTowerEquiv_algebraMap ρA ρB hAB,
    (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n).symm).hom.commutes]

private theorem standardResolutionEquiv_δ
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a))
    (n : ℕ) (j : Fin (n + 2))
    (p : (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk (n + 1)))) :
    standardResolutionEquiv ρA ρB n ((standardResolution.{u, u} A₁ B₁).left.δ j p) =
      (standardResolution.{v, v} A₂ B₂).left.δ j (standardResolutionEquiv ρA ρB (n + 1) p) := by
  rw [standardResolution_delta_apply.{u, u} A₁ B₁ n j p,
    standardResolution_delta_apply.{v, v} A₂ B₂ n j (standardResolutionEquiv ρA ρB (n + 1) p)]
  change eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n).symm
      (standardTowerEquiv ρA ρB (n + 1)
        (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n)
          (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ n).symm _))) =
    eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n).symm
      (standardTowerFace.{v, v} A₂ B₂ (n + 1) j
        (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ (n + 1))
          (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ (n + 1)).symm _)))
  rw [eqToHom_eqToHom_apply, eqToHom_eqToHom_apply]
  exact congrArg _ (standardTowerEquiv_face ρA ρB hAB (n + 1) j _)

private theorem standardResolutionEquiv_augmentation
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) :
    ∀ (n : ℕ) (p : (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n))),
      standardResolutionAugmentationHom.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) (standardResolutionEquiv ρA ρB n p) =
        ρB (standardResolutionAugmentationHom.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) p)
  | 0, p => by
      have hp : p = eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0).symm
          (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0) p) := by
        rw [eqToHom_eqToHom_apply]
      rw [hp]
      refine DFunLike.congr_fun (standardTower_succ_hom_ext.{u, u} A₁ B₁ 0
        (f := ((standardResolutionAugmentationHom.{v, v} A₂ B₂ (op (SimplexCategory.mk 0))).comp
          (standardResolutionEquiv ρA ρB 0).toRingHom).comp
            (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0).symm).hom.toRingHom)
        (g := (ρB.toRingHom.comp
          (standardResolutionAugmentationHom.{u, u} A₁ B₁ (op (SimplexCategory.mk 0)))).comp
            (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0).symm).hom.toRingHom)
        (fun a => by
          simp only [RingHom.coe_comp, Function.comp_apply, hom_toRingHom_apply,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          rw [(eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0).symm).hom.commutes a,
            standardResolutionEquiv_algebraMap ρA ρB hAB 0 a,
            standardResolutionAugmentationHom_algebraMap,
            standardResolutionAugmentationHom_algebraMap, hAB a])
        (fun b => by
          simp only [RingHom.coe_comp, Function.comp_apply, hom_toRingHom_apply,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          let b' : B₁ := b
          have heqX : standardResolutionEquiv ρA ρB 0
              (standardResolutionTowerX.{u, u} A₁ B₁ 0 b) =
              standardResolutionTowerX.{v, v} A₂ B₂ 0 (ρB b') := by
            change eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ 0).symm
                (standardTowerEquiv ρA ρB 1
                  (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0)
                    (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁ B₁ 0).symm _))) = _
            rw [eqToHom_eqToHom_apply, standardTowerEquiv_standardTowerX]
            rfl
          change standardResolutionAugmentationHom.{v, v} A₂ B₂ (op (SimplexCategory.mk 0))
              (standardResolutionEquiv ρA ρB 0 (standardResolutionTowerX.{u, u} A₁ B₁ 0 b)) =
            ρB (standardResolutionAugmentationHom.{u, u} A₁ B₁ (op (SimplexCategory.mk 0))
              (standardResolutionTowerX.{u, u} A₁ B₁ 0 b))
          rw [heqX]
          have hR1 := standardResolutionAugmentationHom_standardResolutionTowerX_zero.{v, v} A₂ B₂ (ρB b')
          have hR2 := standardResolutionAugmentationHom_standardResolutionTowerX_zero.{u, u} A₁ B₁ b
          exact hR1.trans (congrArg ρB hR2.symm))) _
  | n + 1, p => by
      rw [← standardResolutionAugmentationHom_delta_zero.{u, u} A₁ B₁ n p,
        ← standardResolutionAugmentationHom_delta_zero.{v, v} A₂ B₂ n _,
        ← standardResolutionEquiv_δ ρA ρB hAB n 0 p]
      exact standardResolutionEquiv_augmentation ρA ρB hAB n _

private theorem standardTowerEquiv_squareMap
    {A₁ A₁' : Type u} [CommRing A₁] [CommRing A₁']
    {B₁ : CommAlgCat.{u} A₁} {B₁' : CommAlgCat.{u} A₁'}
    {A₂ A₂' : Type v} [CommRing A₂] [CommRing A₂']
    {B₂ : CommAlgCat.{v} A₂} {B₂' : CommAlgCat.{v} A₂'}
    (sq₁ : AlgebraSquare.{u, u, u} A₁ A₁' B₁ B₁')
    (sq₂ : AlgebraSquare.{v, v, v} A₂ A₂' B₂ B₂')
    (ρA : A₁ ≃+* A₂) (ρA' : A₁' ≃+* A₂') (ρB : B₁ ≃+* B₂) (ρB' : B₁' ≃+* B₂')
    (hbase : ∀ a, ρA' (sq₁.base a) = sq₂.base (ρA a))
    (hmap : ∀ b, ρB' (sq₁.map b) = sq₂.map (ρB b)) :
    ∀ (n : ℕ) (p : standardTower.{u, u} A₁ B₁ n),
      standardTowerEquiv ρA' ρB' n (standardTowerMap.{u, u, u} sq₁ n p) =
        standardTowerMap.{v, v, v} sq₂ n (standardTowerEquiv ρA ρB n p)
  | 0, b => hmap b
  | n + 1, p => by
      have hhom : (standardTowerEquiv ρA' ρB' (n + 1)).toRingHom.comp
            (standardTowerMap.{u, u, u} sq₁ (n + 1)) =
          (standardTowerMap.{v, v, v} sq₂ (n + 1)).comp
            (standardTowerEquiv ρA ρB (n + 1)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change (MvPolynomial.renameEquiv A₂' (standardTowerEquiv ρA' ρB' n).toEquiv)
              ((MvPolynomial.mapEquiv _ ρA')
                (MvPolynomial.rename (standardTowerMap.{u, u, u} sq₁ n)
                  (MvPolynomial.map sq₁.base (MvPolynomial.C a)))) =
            MvPolynomial.rename (standardTowerMap.{v, v, v} sq₂ n)
              (MvPolynomial.map sq₂.base
                ((MvPolynomial.renameEquiv A₂ (standardTowerEquiv ρA ρB n).toEquiv)
                  ((MvPolynomial.mapEquiv _ ρA) (MvPolynomial.C a))))
          rw [MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.mapEquiv_apply,
            MvPolynomial.map_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
            MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.renameEquiv_apply,
            MvPolynomial.rename_C, MvPolynomial.map_C, MvPolynomial.rename_C]
          exact congrArg MvPolynomial.C (hbase a)
        · intro q
          let q' : standardTower.{u, u} A₁ B₁ n := q
          change standardTowerEquiv ρA' ρB' (n + 1)
              (standardTowerMap.{u, u, u} sq₁ (n + 1) (standardTowerX.{u, u} A₁ B₁ n q')) =
            standardTowerMap.{v, v, v} sq₂ (n + 1)
              (standardTowerEquiv ρA ρB (n + 1) (standardTowerX.{u, u} A₁ B₁ n q'))
          rw [standardTowerMap_standardTowerX, standardTowerEquiv_standardTowerX,
            standardTowerEquiv_standardTowerX, standardTowerMap_standardTowerX,
            standardTowerEquiv_squareMap sq₁ sq₂ ρA ρA' ρB ρB' hbase hmap n q']
      exact DFunLike.congr_fun hhom p

private theorem standardResolutionEquiv_squareMap
    {A₁ A₁' : Type u} [CommRing A₁] [CommRing A₁']
    {B₁ : CommAlgCat.{u} A₁} {B₁' : CommAlgCat.{u} A₁'}
    {A₂ A₂' : Type v} [CommRing A₂] [CommRing A₂']
    {B₂ : CommAlgCat.{v} A₂} {B₂' : CommAlgCat.{v} A₂'}
    (sq₁ : AlgebraSquare.{u, u, u} A₁ A₁' B₁ B₁')
    (sq₂ : AlgebraSquare.{v, v, v} A₂ A₂' B₂ B₂')
    (ρA : A₁ ≃+* A₂) (ρA' : A₁' ≃+* A₂') (ρB : B₁ ≃+* B₂) (ρB' : B₁' ≃+* B₂')
    (hbase : ∀ a, ρA' (sq₁.base a) = sq₂.base (ρA a))
    (hmap : ∀ b, ρB' (sq₁.map b) = sq₂.map (ρB b))
    (n : ℕ) (p : (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n))) :
    standardResolutionEquiv ρA' ρB' n (standardResolutionSquareMap.{u, u, u} sq₁ (op (SimplexCategory.mk n)) p) =
      standardResolutionSquareMap.{v, v, v} sq₂ (op (SimplexCategory.mk n)) (standardResolutionEquiv ρA ρB n p) := by
  rw [standardResolutionSquareMap_apply, standardResolutionSquareMap_apply]
  change eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂' B₂' n).symm
      (standardTowerEquiv ρA' ρB' (n + 1)
        (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁' B₁' n)
          (eqToHom (standardResolution_obj_eq_standardTower.{u, u} A₁' B₁' n).symm _))) =
    eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂' B₂' n).symm
      (standardTowerMap.{v, v, v} sq₂ (n + 1)
        (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n)
          (eqToHom (standardResolution_obj_eq_standardTower.{v, v} A₂ B₂ n).symm _)))
  rw [eqToHom_eqToHom_apply, eqToHom_eqToHom_apply]
  exact congrArg _ (standardTowerEquiv_squareMap sq₁ sq₂ ρA ρA' ρB ρB' hbase hmap (n + 1) _)

/-- Cross-universe `ρB`-semilinear map on `cotangentTerm` induced by compatible ring equivalences. -/
private def cotangentTermCrossHom
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (n : ℕ) :
    cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) →ₛₗ[ρB.toRingHom]
      cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) :=
  let P₁ := (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n))
  let P₂ := (standardResolution.{v, v} A₂ B₂).left.obj (op (SimplexCategory.mk n))
  let eP : P₁ ≃+* P₂ := standardResolutionEquiv ρA ρB n
  let ε₁ : P₁ →+* B₁ := standardResolutionAugmentationHom.{u, u} A₁ B₁ (op (SimplexCategory.mk n))
  let ε₂ : P₂ →+* B₂ := standardResolutionAugmentationHom.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
  let B₁res : ModuleCat.{u} P₁ := (ModuleCat.restrictScalars.{u} ε₁).obj (ModuleCat.of B₁ B₁)
  let M₂ := cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
  letI : Algebra A₁ A₂ := ρA.toRingHom.toAlgebra
  letI : Algebra P₁ P₂ := eP.toRingHom.toAlgebra
  letI : Algebra A₁ P₂ := ((algebraMap A₂ P₂).comp ρA.toRingHom).toAlgebra
  haveI : IsScalarTower A₁ A₂ P₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A₁ P₁ P₂ := IsScalarTower.of_algebraMap_eq fun a =>
    (standardResolutionEquiv_algebraMap ρA ρB hAB n a).symm
  letI : Module P₁ M₂ := Module.compHom M₂ (ρB.toRingHom.comp ε₁)
  let ωmap : Ω[P₁⁄A₁] →ₗ[P₁] M₂ :=
    { toFun := fun ω =>
        cotangentTermMk.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
          (KaehlerDifferential.map A₁ A₂ P₁ P₂ ω)
      map_add' := fun x y => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun p ω => by
        change cotangentTermMk.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
            (KaehlerDifferential.map A₁ A₂ P₁ P₂ (p • ω)) =
          ρB (ε₁ p) • cotangentTermMk.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
            (KaehlerDifferential.map A₁ A₂ P₁ P₂ ω)
        have hsm : KaehlerDifferential.map A₁ A₂ P₁ P₂ (p • ω) =
            (eP p) • KaehlerDifferential.map A₁ A₂ P₁ P₂ ω :=
          (KaehlerDifferential.map A₁ A₂ P₁ P₂).map_smul p ω
        rw [hsm, (cotangentTermMk.{v, v} A₂ B₂ (op (SimplexCategory.mk n))).hom.map_smul]
        exact congrArg (fun r : B₂ => r •
            cotangentTermMk.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
              (KaehlerDifferential.map A₁ A₂ P₁ P₂ ω))
          (standardResolutionEquiv_augmentation ρA ρB hAB n p) }
  let bil : B₁res →ₗ[P₁] (ModuleCat.of P₁ Ω[P₁⁄A₁]) →ₗ[P₁] M₂ :=
    { toFun := fun b =>
        { toFun := fun ω => ρB b • ωmap ω
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun p ω => by
            change ρB b • ωmap (p • ω) = ρB (ε₁ p) • (ρB b • ωmap ω)
            have hω : ωmap (p • ω) = ρB (ε₁ p) • ωmap ω := ωmap.map_smul p ω
            rw [hω, smul_smul, smul_smul, mul_comm] }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro ω
        let b₁' : B₁ := b₁
        let b₂' : B₁ := b₂
        change ρB (b₁' + b₂') • ωmap ω = ρB b₁' • ωmap ω + ρB b₂' • ωmap ω
        rw [map_add, add_smul]
      map_smul' := fun p b => by
        apply LinearMap.ext; intro ω
        let b' : B₁ := b
        change ρB (ε₁ p * b') • ωmap ω = ρB (ε₁ p) • (ρB b' • ωmap ω)
        rw [map_mul, mul_smul] }
  let liftB₁ : B₁ → B₁res := fun b => b
  let fP : (B₁res ⊗[P₁] (ModuleCat.of P₁ Ω[P₁⁄A₁])) →ₗ[P₁] M₂ :=
    TensorProduct.lift bil
  { toFun := fP
    map_add' := fP.map_add
    map_smul' := fun b x => by
      induction x using TensorProduct.inductionOn with
      | tmul b' ω =>
        let b'' : B₁ := b'
        change fP (liftB₁ (b * b'') ⊗ₜ[P₁] ω) = ρB b • fP (b' ⊗ₜ[P₁] ω)
        rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        change ρB (b * b'') • ωmap ω = ρB b • (ρB b'' • ωmap ω)
        rw [map_mul, mul_smul]
      | add x y hx hy =>
        let x' : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) := x
        let y' : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) := y
        have hsm : b • (x' + y') = b • x' + b • y' := smul_add b x' y'
        change fP (b • (x' + y')) = ρB b • fP (x + y)
        rw [hsm]
        exact (fP.map_add (b • x') (b • y')).trans
          ((congrArg₂ (· + ·) hx hy).trans
            ((smul_add (ρB b) (fP x) (fP y)).symm.trans (congrArg (ρB b • ·) (fP.map_add x y).symm))) }

private theorem cotangentTermCrossHom_differential
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (n : ℕ)
    (p : (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n))) :
    cotangentTermCrossHom ρA ρB hAB n (cotangentTermDifferential.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) p) =
      cotangentTermDifferential.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) (standardResolutionEquiv ρA ρB n p) := by
  let P₁ := (standardResolution.{u, u} A₁ B₁).left.obj (op (SimplexCategory.mk n))
  let P₂ := (standardResolution.{v, v} A₂ B₂).left.obj (op (SimplexCategory.mk n))
  let eP : P₁ ≃+* P₂ := standardResolutionEquiv ρA ρB n
  let : Algebra A₁ A₂ := ρA.toRingHom.toAlgebra
  let : Algebra P₁ P₂ := eP.toRingHom.toAlgebra
  let : Algebra A₁ P₂ := ((algebraMap A₂ P₂).comp ρA.toRingHom).toAlgebra
  have : IsScalarTower A₁ A₂ P₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A₁ P₁ P₂ := IsScalarTower.of_algebraMap_eq fun a =>
    (standardResolutionEquiv_algebraMap ρA ρB hAB n a).symm
  change ρB 1 • cotangentTermMk.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
      (KaehlerDifferential.map A₁ A₂ P₁ P₂ (KaehlerDifferential.D A₁ P₁ p)) = _
  rw [map_one, one_smul, KaehlerDifferential.map_D]
  rfl

private def cotangentTermCrossEquiv
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (n : ℕ) :
    cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) ≃+
      cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) :=
  have hAB' : ∀ a, ρB.symm (algebraMap A₂ B₂ a) = algebraMap A₁ B₁ (ρA.symm a) := fun a => by
    rw [RingEquiv.symm_apply_eq, hAB, RingEquiv.apply_symm_apply]
  { toFun := cotangentTermCrossHom ρA ρB hAB n
    invFun := cotangentTermCrossHom ρA.symm ρB.symm hAB' n
    map_add' := (cotangentTermCrossHom ρA ρB hAB n).map_add
    left_inv := fun x => by
      let M₁ := cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n))
      let F : M₁ ⟶ M₁ :=
        ModuleCat.homMk
          (AddCommGrpCat.ofHom
            { toFun := fun z => cotangentTermCrossHom ρA.symm ρB.symm hAB' n
                (cotangentTermCrossHom ρA ρB hAB n z)
              map_zero' := by rw [map_zero, map_zero]
              map_add' := fun a b => by rw [map_add, map_add] })
          (fun b => by
            apply AddCommGrpCat.hom_ext
            ext z
            let z' : M₁ := z
            change b • cotangentTermCrossHom ρA.symm ρB.symm hAB' n
                (cotangentTermCrossHom ρA ρB hAB n z') =
              cotangentTermCrossHom ρA.symm ρB.symm hAB' n
                (cotangentTermCrossHom ρA ρB hAB n (b • z'))
            rw [(cotangentTermCrossHom ρA ρB hAB n).map_smulₛₗ,
              (cotangentTermCrossHom ρA.symm ρB.symm hAB' n).map_smulₛₗ]
            simp)
      have hF : F = 𝟙 M₁ := cotangentTerm_hom_ext.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) F (𝟙 _) fun p => by
        change cotangentTermCrossHom ρA.symm ρB.symm hAB' n
          (cotangentTermCrossHom ρA ρB hAB n
            (cotangentTermDifferential.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) p)) = _
        rw [cotangentTermCrossHom_differential, cotangentTermCrossHom_differential,
          ← standardResolutionEquiv_symm_eq, RingEquiv.symm_apply_apply]
        rfl
      exact ConcreteCategory.congr_hom hF x
    right_inv := fun y => by
      let M₂ := cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n))
      let F : M₂ ⟶ M₂ :=
        ModuleCat.homMk
          (AddCommGrpCat.ofHom
            { toFun := fun z => cotangentTermCrossHom ρA ρB hAB n
                (cotangentTermCrossHom ρA.symm ρB.symm hAB' n z)
              map_zero' := by rw [map_zero, map_zero]
              map_add' := fun a b => by rw [map_add, map_add] })
          (fun b => by
            apply AddCommGrpCat.hom_ext
            ext z
            let z' : M₂ := z
            change b • cotangentTermCrossHom ρA ρB hAB n
                (cotangentTermCrossHom ρA.symm ρB.symm hAB' n z') =
              cotangentTermCrossHom ρA ρB hAB n
                (cotangentTermCrossHom ρA.symm ρB.symm hAB' n (b • z'))
            rw [(cotangentTermCrossHom ρA.symm ρB.symm hAB' n).map_smulₛₗ,
              (cotangentTermCrossHom ρA ρB hAB n).map_smulₛₗ]
            simp)
      have hF : F = 𝟙 M₂ := cotangentTerm_hom_ext.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) F (𝟙 _) fun p => by
        change cotangentTermCrossHom ρA ρB hAB n
          (cotangentTermCrossHom ρA.symm ρB.symm hAB' n
            (cotangentTermDifferential.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) p)) = _
        rw [cotangentTermCrossHom_differential, cotangentTermCrossHom_differential,
          ← standardResolutionEquiv_symm_eq, RingEquiv.apply_symm_apply]
        rfl
      exact ConcreteCategory.congr_hom hF y }

/-- Cross-universe additive equivalence on `cotangentComplex` in every degree `i : ℤ`. -/
private def cotangentComplexCrossEquiv
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (i : ℤ) :
    (cotangentComplex.{u, u} A₁ B₁).X i ≃+ (cotangentComplex.{v, v} A₂ B₂).X i :=
  if hi : i ≤ 0 then
    let n : ℕ := i.natAbs
    have hn : -(n : ℤ) = i := by omega
    let e1 := (eqToIso (congrArg (cotangentComplex.{u, u} A₁ B₁).X hn.symm) ≪≫
      cotangentComplex_degreeIso.{u, u} A₁ B₁ n).toLinearEquiv.toAddEquiv
    let e2 := (eqToIso (congrArg (cotangentComplex.{v, v} A₂ B₂).X hn.symm) ≪≫
      cotangentComplex_degreeIso.{v, v} A₂ B₂ n).toLinearEquiv.toAddEquiv
    e1.trans ((cotangentTermCrossEquiv ρA ρB hAB n).trans e2.symm)
  else
    have hz1 : IsZero ((cotangentComplex.{u, u} A₁ B₁).X i) :=
      cotangentComplex_isZero_pos A₁ B₁ i (by omega)
    have hz2 : IsZero ((cotangentComplex.{v, v} A₂ B₂).X i) :=
      cotangentComplex_isZero_pos A₂ B₂ i (by omega)
    have : Subsingleton ((cotangentComplex.{u, u} A₁ B₁).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp hz1
    have : Subsingleton ((cotangentComplex.{v, v} A₂ B₂).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp hz2
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => (add_zero 0).symm }

private theorem cotangentComplexCrossEquiv_smul
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (i : ℤ)
    (b : B₁) (x : (cotangentComplex.{u, u} A₁ B₁).X i) :
    cotangentComplexCrossEquiv ρA ρB hAB i (b • x) =
      ρB b • cotangentComplexCrossEquiv ρA ρB hAB i x := by
  unfold cotangentComplexCrossEquiv
  split_ifs with hi
  · dsimp only [AddEquiv.trans_apply]
    have h1 : (eqToIso (congrArg (cotangentComplex.{u, u} A₁ B₁).X (show -(i.natAbs : ℤ) = i by omega).symm) ≪≫
        cotangentComplex_degreeIso.{u, u} A₁ B₁ i.natAbs).toLinearEquiv.toAddEquiv (b • x) =
      b • (eqToIso (congrArg (cotangentComplex.{u, u} A₁ B₁).X (show -(i.natAbs : ℤ) = i by omega).symm) ≪≫
        cotangentComplex_degreeIso.{u, u} A₁ B₁ i.natAbs).toLinearEquiv.toAddEquiv x :=
      ((eqToIso (congrArg (cotangentComplex.{u, u} A₁ B₁).X (show -(i.natAbs : ℤ) = i by omega).symm) ≪≫
        cotangentComplex_degreeIso.{u, u} A₁ B₁ i.natAbs).toLinearEquiv).map_smul b x
    rw [h1]
    let w : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk i.natAbs)) :=
      (eqToIso (congrArg (cotangentComplex.{u, u} A₁ B₁).X (show -(i.natAbs : ℤ) = i by omega).symm) ≪≫
        cotangentComplex_degreeIso.{u, u} A₁ B₁ i.natAbs).toLinearEquiv.toAddEquiv x
    have h2 : cotangentTermCrossEquiv ρA ρB hAB i.natAbs (b • w) =
        ρB b • cotangentTermCrossEquiv ρA ρB hAB i.natAbs w :=
      (cotangentTermCrossHom ρA ρB hAB i.natAbs).map_smulₛₗ b w
    rw [h2]
    exact ((eqToIso (congrArg (cotangentComplex.{v, v} A₂ B₂).X (show -(i.natAbs : ℤ) = i by omega).symm) ≪≫
      cotangentComplex_degreeIso.{v, v} A₂ B₂ i.natAbs).toLinearEquiv.symm).map_smul (ρB b) _
  · have hz2 : IsZero ((cotangentComplex.{v, v} A₂ B₂).X i) :=
      cotangentComplex_isZero_pos A₂ B₂ i (by omega)
    have : Subsingleton ((cotangentComplex.{v, v} A₂ B₂).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp hz2
    exact Subsingleton.elim _ _

private theorem cotangentComplexCrossEquiv_neg_nat
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (n : ℕ)
    (x : (cotangentComplex.{u, u} A₁ B₁).X (-(n : ℤ))) :
    (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).hom
        (cotangentComplexCrossEquiv ρA ρB hAB (-(n : ℤ)) x) =
      cotangentTermCrossEquiv ρA ρB hAB n
        ((cotangentComplex_degreeIso.{u, u} A₁ B₁ n).hom x) := by
  unfold cotangentComplexCrossEquiv
  have hi : (-(n : ℤ)) ≤ 0 := by omega
  rw [dite_eq_left hi]
  dsimp only
  have hgen : ∀ (m : ℕ) (hm : -(m : ℤ) = -(n : ℤ)),
      (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).hom
        (((eqToIso (congrArg (cotangentComplex.{u, u} A₁ B₁).X hm.symm) ≪≫
          cotangentComplex_degreeIso.{u, u} A₁ B₁ m).toLinearEquiv.toAddEquiv.trans
          ((cotangentTermCrossEquiv ρA ρB hAB m).trans
            (eqToIso (congrArg (cotangentComplex.{v, v} A₂ B₂).X hm.symm) ≪≫
              cotangentComplex_degreeIso.{v, v} A₂ B₂ m).toLinearEquiv.toAddEquiv.symm)) x) =
        cotangentTermCrossEquiv ρA ρB hAB n
          ((cotangentComplex_degreeIso.{u, u} A₁ B₁ n).hom x) := by
    intro m hm
    have hmn : m = n := by omega
    subst hmn
    simp [Iso.toLinearEquiv]
  exact hgen (-(n : ℤ)).natAbs (by omega)

private theorem cotangentComplexCrossEquiv_d
    {A₁ : Type u} [CommRing A₁] {B₁ : CommAlgCat.{u} A₁}
    {A₂ : Type v} [CommRing A₂] {B₂ : CommAlgCat.{v} A₂}
    (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂)
    (hAB : ∀ a, ρB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (ρA a)) (i j : ℤ)
    (x : (cotangentComplex.{u, u} A₁ B₁).X i) :
    cotangentComplexCrossEquiv ρA ρB hAB j ((cotangentComplex.{u, u} A₁ B₁).d i j x) =
      (cotangentComplex.{v, v} A₂ B₂).d i j (cotangentComplexCrossEquiv ρA ρB hAB i x) := by
  by_cases hrel : (ComplexShape.up ℤ).Rel i j
  · change i + 1 = j at hrel
    by_cases hj : j ≤ 0
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, -(n : ℤ) = j := ⟨j.natAbs, by omega⟩
      have hi : i = -((n + 1 : ℕ) : ℤ) := by omega
      subst hi
      apply (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).toLinearEquiv.injective
      change (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).hom _ =
        (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).hom _
      rw [cotangentComplexCrossEquiv_neg_nat, cotangentComplex_d, cotangentComplex_d]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [cotangentComplexCrossEquiv_neg_nat]
      have hcancel₁ : ∀ (f : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)))
          (z : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1)))),
          (cotangentComplex_degreeIso.{u, u} A₁ B₁ n).hom
            ((f ≫ (cotangentComplex_degreeIso.{u, u} A₁ B₁ n).inv).hom z) = f.hom z := by
        intro f z
        change ((f ≫ (cotangentComplex_degreeIso.{u, u} A₁ B₁ n).inv) ≫
            (cotangentComplex_degreeIso.{u, u} A₁ B₁ n).hom).hom z = f.hom z
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hcancel₂ : ∀ (f : cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n)))
          (z : cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1)))),
          (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).hom
            ((f ≫ (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).inv).hom z) = f.hom z := by
        intro f z
        change ((f ≫ (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).inv) ≫
            (cotangentComplex_degreeIso.{v, v} A₂ B₂ n).hom).hom z = f.hom z
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      set y : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) :=
        (cotangentComplex_degreeIso.{u, u} A₁ B₁ (n + 1)).hom x
      refine Eq.trans (congrArg (cotangentTermCrossEquiv ρA ρB hAB n)
          (hcancel₁ (AlgebraicTopology.AlternatingFaceMapComplex.objD
            (cotangentSimplicialModule.{u, u} A₁ B₁).object n) y))
        (Eq.trans ?_
          (hcancel₂ (AlgebraicTopology.AlternatingFaceMapComplex.objD
            (cotangentSimplicialModule.{v, v} A₂ B₂).object n)
            (cotangentTermCrossEquiv ρA ρB hAB (n + 1) y)).symm)
      have hδ : ∀ (k : Fin (n + 2)) (z : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1)))),
          cotangentTermCrossHom ρA ρB hAB n
            (((cotangentSimplicialModule.{u, u} A₁ B₁).object.δ k) z) =
          (((cotangentSimplicialModule.{v, v} A₂ B₂).object.δ k)
            (cotangentTermCrossHom ρA ρB hAB (n + 1) z)) := by
        intro k z
        have hAB' : ∀ a, ρB.symm (algebraMap A₂ B₂ a) = algebraMap A₁ B₁ (ρA.symm a) := fun a => by
          rw [RingEquiv.symm_apply_eq, hAB, RingEquiv.apply_symm_apply]
        apply (cotangentTermCrossEquiv ρA ρB hAB n).symm.injective
        let δ₁ : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) :=
          (cotangentSimplicialModule.{u, u} A₁ B₁).object.δ k
        let δ₂ : cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n)) :=
          (cotangentSimplicialModule.{v, v} A₂ B₂).object.δ k
        let lhsM : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) := δ₁
        let rhsM : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)) :=
          ModuleCat.homMk
            (AddCommGrpCat.ofHom
              { toFun := fun w => cotangentTermCrossHom ρA.symm ρB.symm hAB' n
                  (δ₂ (cotangentTermCrossHom ρA ρB hAB (n + 1) w))
                map_zero' := by rw [map_zero, map_zero, map_zero]
                map_add' := fun w₁ w₂ => by rw [map_add, map_add, map_add] })
            (fun b => by
              apply AddCommGrpCat.hom_ext
              ext w
              let w' : cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) := w
              change b • cotangentTermCrossHom ρA.symm ρB.symm hAB' n
                  (δ₂ (cotangentTermCrossHom ρA ρB hAB (n + 1) w')) =
                cotangentTermCrossHom ρA.symm ρB.symm hAB' n
                  (δ₂ (cotangentTermCrossHom ρA ρB hAB (n + 1) (b • w')))
              rw [(cotangentTermCrossHom ρA ρB hAB (n + 1)).map_smulₛₗ, δ₂.hom.map_smul,
                (cotangentTermCrossHom ρA.symm ρB.symm hAB' n).map_smulₛₗ]
              simp)
        have heqM : lhsM = rhsM :=
          cotangentTerm_hom_ext.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) lhsM rhsM fun p => by
            apply (cotangentTermCrossEquiv ρA ρB hAB n).injective
            change cotangentTermCrossHom ρA ρB hAB n (lhsM (cotangentTermDifferential _ _ _ p)) =
              (cotangentTermCrossEquiv ρA ρB hAB n)
                ((cotangentTermCrossEquiv ρA ρB hAB n).symm
                  (δ₂ (cotangentTermCrossHom ρA ρB hAB (n + 1)
                    (cotangentTermDifferential _ _ _ p))))
            rw [AddEquiv.apply_symm_apply]
            change cotangentTermCrossHom ρA ρB hAB n
                ((cotangentSimplicialModule.{u, u} A₁ B₁).object.map (SimplexCategory.δ k).op
                  (cotangentTermDifferential _ _ _ p)) =
              (cotangentSimplicialModule.{v, v} A₂ B₂).object.map (SimplexCategory.δ k).op
                (cotangentTermCrossHom ρA ρB hAB (n + 1)
                  (cotangentTermDifferential _ _ _ p))
            rw [cotangentSimplicialModule_map_differential,
              cotangentTermCrossHom_differential, cotangentTermCrossHom_differential,
              cotangentSimplicialModule_map_differential]
            congr 1
            exact standardResolutionEquiv_δ ρA ρB hAB n k p
        have hleft : (cotangentTermCrossEquiv ρA ρB hAB n).symm
            (cotangentTermCrossHom ρA ρB hAB n (lhsM z)) = lhsM z :=
          (cotangentTermCrossEquiv ρA ρB hAB n).symm_apply_apply (lhsM z)
        exact hleft.trans (ConcreteCategory.congr_hom heqM z)
      let f₁ : Fin (n + 2) →
          (cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) →ₗ[B₁]
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n))) :=
        fun k => (((-1 : ℤ) ^ (k : ℕ) •
          ((cotangentSimplicialModule.{u, u} A₁ B₁).object.δ k :
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n))))).hom
      let f₂ : Fin (n + 2) →
          (cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1))) →ₗ[B₂]
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n))) :=
        fun k => (((-1 : ℤ) ^ (k : ℕ) •
          ((cotangentSimplicialModule.{v, v} A₂ B₂).object.δ k :
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n))))).hom
      change cotangentTermCrossEquiv ρA ρB hAB n
          ((∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
            ((cotangentSimplicialModule.{u, u} A₁ B₁).object.δ k :
              cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
              cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n)))).hom y) =
        (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
          ((cotangentSimplicialModule.{v, v} A₂ B₂).object.δ k :
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n)))).hom
          (cotangentTermCrossEquiv ρA ρB hAB (n + 1) y)
      rw [ModuleCat.hom_sum, ModuleCat.hom_sum]
      change cotangentTermCrossEquiv ρA ρB hAB n ((∑ k ∈ Finset.univ, f₁ k) y) =
        (∑ k ∈ Finset.univ, f₂ k) (cotangentTermCrossEquiv ρA ρB hAB (n + 1) y)
      rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f₁, f₂]
      rw [ModuleCat.hom_zsmul, ModuleCat.hom_zsmul]
      change cotangentTermCrossEquiv ρA ρB hAB n
          (((-1 : ℤ) ^ (k : ℕ)) •
            (((cotangentSimplicialModule.{u, u} A₁ B₁).object.δ k :
              cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk (n + 1))) ⟶
              cotangentTerm.{u, u} A₁ B₁ (op (SimplexCategory.mk n))) y)) =
        ((-1 : ℤ) ^ (k : ℕ)) •
          (((cotangentSimplicialModule.{v, v} A₂ B₂).object.δ k :
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk (n + 1))) ⟶
            cotangentTerm.{v, v} A₂ B₂ (op (SimplexCategory.mk n)))
            (cotangentTermCrossEquiv ρA ρB hAB (n + 1) y))
      exact (map_zsmul (cotangentTermCrossEquiv ρA ρB hAB n) ((-1 : ℤ) ^ (k : ℕ)) _).trans
        (congrArg (((-1 : ℤ) ^ (k : ℕ)) • ·) (hδ k y))
    · have hz2 : IsZero ((cotangentComplex.{v, v} A₂ B₂).X j) :=
        cotangentComplex_isZero_pos A₂ B₂ j (by omega)
      have : Subsingleton ((cotangentComplex.{v, v} A₂ B₂).X j) :=
        ModuleCat.isZero_iff_subsingleton.mp hz2
      exact Subsingleton.elim _ _
  · rw [(cotangentComplex.{u, u} A₁ B₁).shape i j hrel,
      (cotangentComplex.{v, v} A₂ B₂).shape i j hrel]
    simp

/-- Transport of the algebraic fundamental composite
`L_{B/R} ⊗_B C ⟶ L_{C/R} ⟶ L_{C/A}` across compatible ring equivalences in arbitrary
universes: if it is a quasi-isomorphism for the first four rings, so it is for the other four, and
if it is an epimorphism on homology in a degree, so it is for the other four. -/
theorem fundamentalComplexMap_transport_of_ringEquiv
    {R₁ A₁ B₁ C₁ : Type u} [CommRing R₁] [CommRing A₁] [CommRing B₁] [CommRing C₁]
    [Algebra R₁ A₁] [Algebra R₁ B₁] [Algebra R₁ C₁] [Algebra A₁ C₁] [Algebra B₁ C₁]
    [IsScalarTower R₁ A₁ C₁] [IsScalarTower R₁ B₁ C₁]
    {R₂ A₂ B₂ C₂ : Type v} [CommRing R₂] [CommRing A₂] [CommRing B₂] [CommRing C₂]
    [Algebra R₂ A₂] [Algebra R₂ B₂] [Algebra R₂ C₂] [Algebra A₂ C₂] [Algebra B₂ C₂]
    [IsScalarTower R₂ A₂ C₂] [IsScalarTower R₂ B₂ C₂]
    (ρR : R₁ ≃+* R₂) (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) (ρC : C₁ ≃+* C₂)
    (hRA : ∀ r, ρA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (ρR r))
    (hRB : ∀ r, ρB (algebraMap R₁ B₁ r) = algebraMap R₂ B₂ (ρR r))
    (hAC : ∀ a, ρC (algebraMap A₁ C₁ a) = algebraMap A₂ C₂ (ρA a))
    (hBC : ∀ b, ρC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (ρB b)) :
    (QuasiIso
      (cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
          (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
          (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
        cotangentComplexBaseRingMap R₁ A₁ C₁) →
      QuasiIso
      (cotangentExtendScalarsComplexMap (A := R₂) (A' := R₂)
          (B := CommAlgCat.of R₂ B₂) (B' := CommAlgCat.of R₂ C₂)
          (IsScalarTower.toAlgHom R₂ B₂ C₂) ≫
        cotangentComplexBaseRingMap R₂ A₂ C₂)) ∧
    ∀ i : ℤ, Epi (HomologicalComplex.homologyMap
      (cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
          (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
          (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
        cotangentComplexBaseRingMap R₁ A₁ C₁) i) →
      Epi (HomologicalComplex.homologyMap
      (cotangentExtendScalarsComplexMap (A := R₂) (A' := R₂)
          (B := CommAlgCat.of R₂ B₂) (B' := CommAlgCat.of R₂ C₂)
          (IsScalarTower.toAlgHom R₂ B₂ C₂) ≫
        cotangentComplexBaseRingMap R₂ A₂ C₂) i) := by
  let φ₁ := cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
      (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
      (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
    cotangentComplexBaseRingMap R₁ A₁ C₁
  let φ₂ := cotangentExtendScalarsComplexMap (A := R₂) (A' := R₂)
      (B := CommAlgCat.of R₂ B₂) (B' := CommAlgCat.of R₂ C₂)
      (IsScalarTower.toAlgHom R₂ B₂ C₂) ≫
    cotangentComplexBaseRingMap R₂ A₂ C₂
  -- Helper: cross-universe `AddEquiv` on base-changed modules `extendScalars M₁ ≃+ extendScalars M₂`.
  let C₁res : ModuleCat.{u} B₁ :=
    (ModuleCat.restrictScalars.{u} (algebraMap B₁ C₁)).obj (ModuleCat.of C₁ C₁)
  let C₂res : ModuleCat.{v} B₂ :=
    (ModuleCat.restrictScalars.{v} (algebraMap B₂ C₂)).obj (ModuleCat.of C₂ C₂)
  let liftC₁ : C₁ → C₁res := fun c => c
  let liftC₂ : C₂ → C₂res := fun c => c
  let mkTensorEquiv :
      ∀ {M₁ : ModuleCat.{u} B₁} {M₂ : ModuleCat.{v} B₂}
        (eM : M₁ ≃+ M₂) (heM : ∀ (b : B₁) (m : M₁), eM (b • m) = ρB b • eM m),
        ((ModuleCat.extendScalars.{u} (algebraMap B₁ C₁)).obj M₁) ≃+
          ((ModuleCat.extendScalars.{v} (algebraMap B₂ C₂)).obj M₂) := fun {M₁} {M₂} eM heM =>
    let EM₁ := (ModuleCat.extendScalars.{u} (algebraMap B₁ C₁)).obj M₁
    let EM₂ := (ModuleCat.extendScalars.{v} (algebraMap B₂ C₂)).obj M₂
    letI : Module B₁ EM₂ := Module.compHom EM₂ (algebraMap B₂ C₂ |>.comp ρB.toRingHom)
    letI : Module B₂ EM₁ := Module.compHom EM₁ (algebraMap B₁ C₁ |>.comp ρB.symm.toRingHom)
    have hBC' : ∀ b, ρC.symm (algebraMap B₂ C₂ b) = algebraMap B₁ C₁ (ρB.symm b) := fun b => by
      rw [RingEquiv.symm_apply_eq, hBC, RingEquiv.apply_symm_apply]
    have heM' : ∀ (b : B₂) (m : M₂), eM.symm (b • m) = ρB.symm b • eM.symm m := fun b m => by
      apply eM.injective
      rw [eM.apply_symm_apply, heM, RingEquiv.apply_symm_apply, eM.apply_symm_apply]
    let toF : (C₁res ⊗[B₁] M₁) →ₗ[B₁] EM₂ :=
      TensorProduct.lift
        { toFun := fun (c : C₁res) =>
            { toFun := fun m => liftC₂ (ρC c) ⊗ₜ[B₂] eM m
              map_add' := fun x y => by
                rw [map_add]
                exact TensorProduct.tmul_add (R := B₂) (liftC₂ (ρC c)) (eM x) (eM y)
              map_smul' := fun b m => by
                change (liftC₂ (ρC c) ⊗ₜ[B₂] eM (b • m) : EM₂) =
                  HSMul.hSMul (α := C₂) (β := EM₂) (algebraMap B₂ C₂ (ρB b))
                    (liftC₂ (ρC c) ⊗ₜ[B₂] eM m)
                rw [heM]
                exact (TensorProduct.smul_tmul (R := B₂) (ρB b) (liftC₂ (ρC c)) (eM m)).symm }
          map_add' := fun c₁ c₂ => by
            apply LinearMap.ext; intro m
            let c₁' : C₁ := c₁
            let c₂' : C₁ := c₂
            change liftC₂ (ρC (c₁' + c₂')) ⊗ₜ[B₂] eM m =
              liftC₂ (ρC c₁') ⊗ₜ[B₂] eM m + liftC₂ (ρC c₂') ⊗ₜ[B₂] eM m
            rw [map_add]
            exact TensorProduct.add_tmul (R := B₂) (liftC₂ (ρC c₁')) (liftC₂ (ρC c₂')) (eM m)
          map_smul' := fun b c => by
            apply LinearMap.ext; intro m
            let c' : C₁ := c
            change (liftC₂ (ρC (algebraMap B₁ C₁ b * c')) ⊗ₜ[B₂] eM m : EM₂) =
              HSMul.hSMul (α := C₂) (β := EM₂) (algebraMap B₂ C₂ (ρB b))
                (liftC₂ (ρC c') ⊗ₜ[B₂] eM m)
            rw [map_mul, hBC]
            rfl }
    let invF : (C₂res ⊗[B₂] M₂) →ₗ[B₂] EM₁ :=
      TensorProduct.lift
        { toFun := fun (c : C₂res) =>
            { toFun := fun m => liftC₁ (ρC.symm c) ⊗ₜ[B₁] eM.symm m
              map_add' := fun x y => by
                rw [map_add]
                exact TensorProduct.tmul_add (R := B₁) (liftC₁ (ρC.symm c)) (eM.symm x) (eM.symm y)
              map_smul' := fun b m => by
                change (liftC₁ (ρC.symm c) ⊗ₜ[B₁] eM.symm (b • m) : EM₁) =
                  HSMul.hSMul (α := C₁) (β := EM₁) (algebraMap B₁ C₁ (ρB.symm b))
                    (liftC₁ (ρC.symm c) ⊗ₜ[B₁] eM.symm m)
                rw [heM']
                exact (TensorProduct.smul_tmul (R := B₁) (ρB.symm b) (liftC₁ (ρC.symm c)) (eM.symm m)).symm }
          map_add' := fun c₁ c₂ => by
            apply LinearMap.ext; intro m
            let c₁' : C₂ := c₁
            let c₂' : C₂ := c₂
            change liftC₁ (ρC.symm (c₁' + c₂')) ⊗ₜ[B₁] eM.symm m =
              liftC₁ (ρC.symm c₁') ⊗ₜ[B₁] eM.symm m +
                liftC₁ (ρC.symm c₂') ⊗ₜ[B₁] eM.symm m
            rw [map_add]
            exact TensorProduct.add_tmul (R := B₁) (liftC₁ (ρC.symm c₁')) (liftC₁ (ρC.symm c₂')) (eM.symm m)
          map_smul' := fun b c => by
            apply LinearMap.ext; intro m
            let c' : C₂ := c
            change (liftC₁ (ρC.symm (algebraMap B₂ C₂ b * c')) ⊗ₜ[B₁] eM.symm m : EM₁) =
              HSMul.hSMul (α := C₁) (β := EM₁) (algebraMap B₁ C₁ (ρB.symm b))
                (liftC₁ (ρC.symm c') ⊗ₜ[B₁] eM.symm m)
            rw [map_mul, hBC']
            rfl }
    { toFun := toF
      invFun := invF
      map_add' := toF.map_add
      left_inv := fun x => by
        induction x using TensorProduct.inductionOn with
        | tmul c m =>
          let c' : C₁ := c
          change liftC₁ (ρC.symm (ρC c')) ⊗ₜ[B₁] eM.symm (eM m) = liftC₁ c' ⊗ₜ[B₁] m
          rw [RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
        | add x y hx hy =>
          rw [toF.map_add]
          exact (invF.map_add (toF x) (toF y)).trans (congrArg₂ (· + ·) hx hy)
      right_inv := fun y => by
        induction y using TensorProduct.inductionOn with
        | tmul c m =>
          let c' : C₂ := c
          change liftC₂ (ρC (ρC.symm c')) ⊗ₜ[B₂] eM (eM.symm m) = liftC₂ c' ⊗ₜ[B₂] m
          rw [RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        | add x y hx hy =>
          rw [invF.map_add]
          exact (toF.map_add (invF x) (invF y)).trans (congrArg₂ (· + ·) hx hy) }
  let F₁ : ModuleCat.{u} C₁ ⥤ AddCommGrpCat.{max u v} :=
    forget₂ (ModuleCat.{u} C₁) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{v, u}
  let F₂ : ModuleCat.{v} C₂ ⥤ AddCommGrpCat.{max u v} :=
    forget₂ (ModuleCat.{v} C₂) AddCommGrpCat.{v} ⋙ AddCommGrpCat.uliftFunctor.{u, v}
  let eSrcIso (i : ℤ) :
      ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars (algebraMap B₁ C₁)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (cotangentComplex.{u, u} R₁ (CommAlgCat.of R₁ B₁)))).X i ≅
      ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars (algebraMap B₂ C₂)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (cotangentComplex.{v, v} R₂ (CommAlgCat.of R₂ B₂)))).X i :=
    (AddEquiv.ulift.{u, v}.trans
      ((mkTensorEquiv
          (cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
            ρR ρB hRB i)
          (cotangentComplexCrossEquiv_smul (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
            ρR ρB hRB i)).trans
        AddEquiv.ulift.{v, u}.symm)).toAddCommGrpIso
  let eTgtIso (i : ℤ) :
      ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentComplex.{u, u} A₁ (CommAlgCat.of A₁ C₁))).X i ≅
      ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentComplex.{v, v} A₂ (CommAlgCat.of A₂ C₂))).X i :=
    (AddEquiv.ulift.{u, v}.trans
      ((cotangentComplexCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
          ρA ρC hAC i).trans AddEquiv.ulift.{v, u}.symm)).toAddCommGrpIso
  let eSrc :
      (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars (algebraMap B₁ C₁)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (cotangentComplex.{u, u} R₁ (CommAlgCat.of R₁ B₁))) ≅
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars (algebraMap B₂ C₂)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (cotangentComplex.{v, v} R₂ (CommAlgCat.of R₂ B₂))) :=
    HomologicalComplex.Hom.isoOfComponents eSrcIso fun i j _ => by
      apply AddCommGrpCat.hom_ext
      ext ⟨x⟩
      induction x using TensorProduct.inductionOn with
      | tmul c m =>
        let c' : C₁ := c
        change ULift.up (liftC₂ (ρC c') ⊗ₜ[B₂]
            ((cotangentComplex.{v, v} R₂ (CommAlgCat.of R₂ B₂)).d i j
              (cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                ρR ρB hRB i m))) =
          ULift.up (liftC₂ (ρC c') ⊗ₜ[B₂]
            cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
              ρR ρB hRB j ((cotangentComplex.{u, u} R₁ (CommAlgCat.of R₁ B₁)).d i j m))
        rw [cotangentComplexCrossEquiv_d]
      | add x y hx hy =>
        let L := ((eSrcIso i).hom ≫
          ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((ModuleCat.extendScalars (algebraMap B₂ C₂)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (cotangentComplex.{v, v} R₂ (CommAlgCat.of R₂ B₂)))).d
            i j).hom
        let R := ((((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((ModuleCat.extendScalars (algebraMap B₁ C₁)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (cotangentComplex.{u, u} R₁ (CommAlgCat.of R₁ B₁)))).d
            i j ≫ (eSrcIso j).hom)).hom
        exact (L.map_add (ULift.up x) (ULift.up y)).trans
          ((congrArg₂ (· + ·) hx hy).trans (R.map_add (ULift.up x) (ULift.up y)).symm)
  let eTgt :
      (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentComplex.{u, u} A₁ (CommAlgCat.of A₁ C₁)) ≅
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentComplex.{v, v} A₂ (CommAlgCat.of A₂ C₂)) :=
    HomologicalComplex.Hom.isoOfComponents eTgtIso fun i j _ => by
      apply AddCommGrpCat.hom_ext
      ext ⟨x⟩
      exact congrArg ULift.up
        (cotangentComplexCrossEquiv_d (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
          ρA ρC hAC i j x).symm
  have hsq :
      (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁ ≫ eTgt.hom =
        eSrc.hom ≫ (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂ := by
    ext i : 2
    ext ⟨x⟩
    induction x using TensorProduct.inductionOn with
    | tmul c m =>
      -- Reduce to `c = 1` via `C₁`-linearity of `φ₁.f i` and `C₂`-linearity of `φ₂.f i`
      let c' : C₁ := c
      let EM₁i := (ModuleCat.extendScalars.{u} (algebraMap B₁ C₁)).obj
        ((cotangentComplex.{u, u} R₁ (CommAlgCat.of R₁ B₁)).X i)
      let EM₂i := (ModuleCat.extendScalars.{v} (algebraMap B₂ C₂)).obj
        ((cotangentComplex.{v, v} R₂ (CommAlgCat.of R₂ B₂)).X i)
      have htmul1 : (c ⊗ₜ[B₁] m : EM₁i) =
          HSMul.hSMul (α := C₁) (β := EM₁i) c' (liftC₁ 1 ⊗ₜ[B₁] m) := by
        change liftC₁ c' ⊗ₜ[B₁] m = liftC₁ (c' * 1) ⊗ₜ[B₁] m
        rw [mul_one]
      have htmul2 : (liftC₂ (ρC c') ⊗ₜ[B₂]
            cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
              ρR ρB hRB i m : EM₂i) =
          HSMul.hSMul (α := C₂) (β := EM₂i) (ρC c')
            (liftC₂ 1 ⊗ₜ[B₂]
              cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                ρR ρB hRB i m) := by
        change liftC₂ (ρC c') ⊗ₜ[B₂] _ = liftC₂ (ρC c' * 1) ⊗ₜ[B₂] _
        rw [mul_one]
      have hstep1 : φ₁.f i (c ⊗ₜ[B₁] m : EM₁i) = c' • φ₁.f i (liftC₁ 1 ⊗ₜ[B₁] m) :=
        (congrArg (φ₁.f i) htmul1).trans ((φ₁.f i).hom.map_smul c' _)
      have hstep2 : φ₂.f i (liftC₂ (ρC c') ⊗ₜ[B₂]
            cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
              ρR ρB hRB i m : EM₂i) =
          ρC c' • φ₂.f i (liftC₂ 1 ⊗ₜ[B₂]
            cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
              ρR ρB hRB i m) :=
        (congrArg (φ₂.f i) htmul2).trans ((φ₂.f i).hom.map_smul (ρC c') _)
      change ULift.up (cotangentComplexCrossEquiv (B₁ := CommAlgCat.of A₁ C₁)
          (B₂ := CommAlgCat.of A₂ C₂) ρA ρC hAC i (φ₁.f i (c ⊗ₜ[B₁] m : EM₁i))) =
        ULift.up (φ₂.f i (liftC₂ (ρC c') ⊗ₜ[B₂]
          cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
            ρR ρB hRB i m : EM₂i))
      rw [hstep1, hstep2, cotangentComplexCrossEquiv_smul]
      congr 2
      by_cases hi : i ≤ 0
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, -(n : ℤ) = i := ⟨i.natAbs, by omega⟩
        apply (cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).toLinearEquiv.injective
        change (cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom _ =
          (cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom _
        rw [cotangentComplexCrossEquiv_neg_nat]
        -- Compute `φ₁.f (-n) (1 ⊗ m)` and `φ₂.f (-n) (1 ⊗ e(m))` via `cotangentExtendScalarsComplexMap_one_tmul`
        have h1 : φ₁.f (-(n : ℤ)) (liftC₁ 1 ⊗ₜ[B₁] m) =
            (cotangentComplexBaseRingMap R₁ A₁ C₁).f (-(n : ℤ))
              ((squareCotangentComplexMap.{u, u, u}
                (idSquare (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₁ B₁ C₁)))).f (-(n : ℤ)) m) := by
          change (cotangentComplexBaseRingMap R₁ A₁ C₁).f (-(n : ℤ))
              ((cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
                (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
                (IsScalarTower.toAlgHom R₁ B₁ C₁)).f (-(n : ℤ)) (liftC₁ 1 ⊗ₜ[B₁] m)) = _
          exact congrArg ((cotangentComplexBaseRingMap R₁ A₁ C₁).f (-(n : ℤ)))
            (cotangentExtendScalarsComplexMap_one_tmul
              (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₁ B₁ C₁)) (-(n : ℤ)) m)
        have h2 : φ₂.f (-(n : ℤ)) (liftC₂ 1 ⊗ₜ[B₂]
              cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                ρR ρB hRB (-(n : ℤ)) m) =
            (cotangentComplexBaseRingMap R₂ A₂ C₂).f (-(n : ℤ))
              ((squareCotangentComplexMap.{v, v, v}
                (idSquare (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₂ B₂ C₂)))).f (-(n : ℤ))
                (cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                  ρR ρB hRB (-(n : ℤ)) m)) := by
          change (cotangentComplexBaseRingMap R₂ A₂ C₂).f (-(n : ℤ))
              ((cotangentExtendScalarsComplexMap (A := R₂) (A' := R₂)
                (B := CommAlgCat.of R₂ B₂) (B' := CommAlgCat.of R₂ C₂)
                (IsScalarTower.toAlgHom R₂ B₂ C₂)).f (-(n : ℤ))
                (liftC₂ 1 ⊗ₜ[B₂] cotangentComplexCrossEquiv
                  (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                  ρR ρB hRB (-(n : ℤ)) m)) = _
          exact congrArg ((cotangentComplexBaseRingMap R₂ A₂ C₂).f (-(n : ℤ)))
            (cotangentExtendScalarsComplexMap_one_tmul
              (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₂ B₂ C₂)) (-(n : ℤ)) _)
        rw [h1, h2]
        -- Combine the two `squareCotangentComplexMap` applications on each side
        let sq₁ : AlgebraSquare.{u, u, u} R₁ A₁ (CommAlgCat.of R₁ B₁) (CommAlgCat.of A₁ C₁) :=
          AlgebraSquare.comp (idSquare (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₁ B₁ C₁)))
            (displaySquare₂ R₁ A₁ C₁)
        let sq₂ : AlgebraSquare.{v, v, v} R₂ A₂ (CommAlgCat.of R₂ B₂) (CommAlgCat.of A₂ C₂) :=
          AlgebraSquare.comp (idSquare (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₂ B₂ C₂)))
            (displaySquare₂ R₂ A₂ C₂)
        have hsq1 : (cotangentComplexBaseRingMap R₁ A₁ C₁).f (-(n : ℤ))
            ((squareCotangentComplexMap.{u, u, u}
              (idSquare (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₁ B₁ C₁)))).f (-(n : ℤ)) m) =
            (squareCotangentComplexMap.{u, u, u} sq₁).f (-(n : ℤ)) m := by
          dsimp [cotangentComplexBaseRingMap, sq₁]
          rw [squareCotangentComplexMap_comp]
          rfl
        have hsq2 : (cotangentComplexBaseRingMap R₂ A₂ C₂).f (-(n : ℤ))
            ((squareCotangentComplexMap.{v, v, v}
              (idSquare (CommAlgCat.ofHom (IsScalarTower.toAlgHom R₂ B₂ C₂)))).f (-(n : ℤ))
              (cotangentComplexCrossEquiv ρR ρB hRB (-(n : ℤ)) m)) =
            (squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ))
              (cotangentComplexCrossEquiv ρR ρB hRB (-(n : ℤ)) m) := by
          dsimp [cotangentComplexBaseRingMap, sq₂]
          rw [squareCotangentComplexMap_comp]
          rfl
        rw [hsq1, hsq2]
        set y : cotangentTerm.{u, u} R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n)) :=
          (cotangentComplex_degreeIso.{u, u} R₁ (CommAlgCat.of R₁ B₁) n).hom m
        have hm : m = (cotangentComplex_degreeIso.{u, u} R₁ (CommAlgCat.of R₁ B₁) n).inv y := by
          simp [y]
        rw [hm]
        have hAC' : ∀ a, ρC.symm (algebraMap A₂ C₂ a) = algebraMap A₁ C₁ (ρA.symm a) := fun a => by
          rw [RingEquiv.symm_apply_eq, hAC, RingEquiv.apply_symm_apply]
        have heq_y :
            cotangentTermCrossHom (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
              ρA ρC hAC n
              ((cotangentComplex_degreeIso.{u, u} A₁ (CommAlgCat.of A₁ C₁) n).hom
                ((squareCotangentComplexMap.{u, u, u} sq₁).f (-(n : ℤ))
                  ((cotangentComplex_degreeIso.{u, u} R₁ (CommAlgCat.of R₁ B₁) n).inv y))) =
            (cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom
              ((squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ))
                ((cotangentComplex_degreeIso.{v, v} R₂ (CommAlgCat.of R₂ B₂) n).inv
                  (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                    ρR ρB hRB n y))) := by
          apply (cotangentTermCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
            ρA ρC hAC n).symm.injective
          let lhsM : cotangentTerm.{u, u} R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n)) ⟶
              (ModuleCat.restrictScalars.{u} (algebraMap B₁ C₁)).obj
                (cotangentTerm.{u, u} A₁ (CommAlgCat.of A₁ C₁) (op (SimplexCategory.mk n))) :=
            (cotangentComplex_degreeIso.{u, u} R₁ (CommAlgCat.of R₁ B₁) n).inv ≫
              (squareCotangentComplexMap.{u, u, u} sq₁).f (-(n : ℤ)) ≫
              (ModuleCat.restrictScalars.{u} (algebraMap B₁ C₁)).map
                (cotangentComplex_degreeIso.{u, u} A₁ (CommAlgCat.of A₁ C₁) n).hom
          let rhsM : cotangentTerm.{u, u} R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n)) ⟶
              (ModuleCat.restrictScalars.{u} (algebraMap B₁ C₁)).obj
                (cotangentTerm.{u, u} A₁ (CommAlgCat.of A₁ C₁) (op (SimplexCategory.mk n))) :=
            ModuleCat.homMk
              (AddCommGrpCat.ofHom
                { toFun := fun z =>
                    cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                      ρA.symm ρC.symm hAC' n
                      ((cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom
                        ((squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ))
                          ((cotangentComplex_degreeIso.{v, v} R₂ (CommAlgCat.of R₂ B₂) n).inv
                            (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁)
                              (B₂ := CommAlgCat.of R₂ B₂) ρR ρB hRB n z))))
                  map_zero' := by
                    rw [map_zero, map_zero, map_zero]
                    exact (congrArg
                      (cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                        ρA.symm ρC.symm hAC' n)
                      (cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom.hom.map_zero).trans
                      (map_zero _)
                  map_add' := fun z₁ z₂ => by
                    rw [map_add, map_add, map_add]
                    exact (congrArg
                      (cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                        ρA.symm ρC.symm hAC' n)
                      ((cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom.hom.map_add _ _)).trans
                      (map_add _ _ _) })
              (fun b => by
                apply AddCommGrpCat.hom_ext
                ext z
                let z' : cotangentTerm.{u, u} R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n)) := z
                change algebraMap B₁ C₁ b •
                    cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                      ρA.symm ρC.symm hAC' n
                      ((cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom
                        ((squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ))
                          ((cotangentComplex_degreeIso.{v, v} R₂ (CommAlgCat.of R₂ B₂) n).inv
                            (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁)
                              (B₂ := CommAlgCat.of R₂ B₂) ρR ρB hRB n z')))) =
                  cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                    ρA.symm ρC.symm hAC' n
                    ((cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom
                      ((squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ))
                        ((cotangentComplex_degreeIso.{v, v} R₂ (CommAlgCat.of R₂ B₂) n).inv
                          (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁)
                            (B₂ := CommAlgCat.of R₂ B₂) ρR ρB hRB n (b • z')))))
                rw [(cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁)
                      (B₂ := CommAlgCat.of R₂ B₂) ρR ρB hRB n).map_smulₛₗ,
                  (cotangentComplex_degreeIso.{v, v} R₂ (CommAlgCat.of R₂ B₂) n).inv.hom.map_smul,
                  ((squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ))).hom.map_smul]
                let t : (cotangentComplex.{v, v} A₂ (CommAlgCat.of A₂ C₂)).X (-(n : ℤ)) :=
                  ((squareCotangentComplexMap.{v, v, v} sq₂).f (-(n : ℤ)))
                    ((cotangentComplex_degreeIso.{v, v} R₂ (CommAlgCat.of R₂ B₂) n).inv
                      (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁)
                        (B₂ := CommAlgCat.of R₂ B₂) ρR ρB hRB n z'))
                have h1 := (cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom.hom.map_smul
                  (algebraMap B₂ C₂ (ρB b)) t
                have h2 := (cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂)
                  (B₂ := CommAlgCat.of A₁ C₁) ρA.symm ρC.symm hAC' n).map_smulₛₗ
                  (algebraMap B₂ C₂ (ρB b))
                  ((cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom t)
                have h3 : ρC.symm (algebraMap B₂ C₂ (ρB b)) = algebraMap B₁ C₁ b := by
                  rw [← hBC b, RingEquiv.symm_apply_apply]
                exact (congrArg (fun c : C₁ => c •
                    cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                      ρA.symm ρC.symm hAC' n
                      ((cotangentComplex_degreeIso.{v, v} A₂ (CommAlgCat.of A₂ C₂) n).hom t))
                    h3.symm).trans
                  (h2.symm.trans (congrArg
                    (cotangentTermCrossHom (B₁ := CommAlgCat.of A₂ C₂) (B₂ := CommAlgCat.of A₁ C₁)
                      ρA.symm ρC.symm hAC' n) h1.symm)) )
          have heqM : lhsM = rhsM :=
            cotangentTerm_hom_ext.{u, u} R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n))
              lhsM rhsM fun p => by
                apply (cotangentTermCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
                  ρA ρC hAC n).injective
                change cotangentTermCrossHom (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
                    ρA ρC hAC n (lhsM (cotangentTermDifferential _ _ _ p)) =
                  (cotangentTermCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
                    ρA ρC hAC n)
                    ((cotangentTermCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
                      ρA ρC hAC n).symm _)
                rw [AddEquiv.apply_symm_apply]
                change cotangentTermCrossHom (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
                    ρA ρC hAC n
                    ((cotangentComplex_degreeIso A₁ (CommAlgCat.of A₁ C₁) n).hom
                      ((squareCotangentComplexMap sq₁).f (-(n : ℤ))
                        ((cotangentComplex_degreeIso R₁ (CommAlgCat.of R₁ B₁) n).inv
                          (cotangentTermDifferential R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n)) p)))) =
                  (cotangentComplex_degreeIso A₂ (CommAlgCat.of A₂ C₂) n).hom
                    ((squareCotangentComplexMap sq₂).f (-(n : ℤ))
                      ((cotangentComplex_degreeIso R₂ (CommAlgCat.of R₂ B₂) n).inv
                        (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                          ρR ρB hRB n
                          (cotangentTermDifferential R₁ (CommAlgCat.of R₁ B₁) (op (SimplexCategory.mk n)) p))))
                rw [cotangentTermCrossHom_differential, squareCotangentComplexMap_differential,
                  squareCotangentComplexMap_differential, cotangentTermCrossHom_differential]
                congr 1
                exact standardResolutionEquiv_squareMap sq₁ sq₂ ρR ρA ρB ρC hRA hBC n p
          have hleft : (cotangentTermCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
              ρA ρC hAC n).symm
              (cotangentTermCrossHom (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
                ρA ρC hAC n (lhsM y)) = lhsM y :=
            (cotangentTermCrossEquiv (B₁ := CommAlgCat.of A₁ C₁) (B₂ := CommAlgCat.of A₂ C₂)
              ρA ρC hAC n).symm_apply_apply (lhsM y)
          exact hleft.trans (ConcreteCategory.congr_hom heqM y)
        have hrew : cotangentComplexCrossEquiv (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
              ρR ρB hRB (-(n : ℤ))
              ((cotangentComplex_degreeIso R₁ (CommAlgCat.of R₁ B₁) n).inv y) =
            (cotangentComplex_degreeIso R₂ (CommAlgCat.of R₂ B₂) n).inv
              (cotangentTermCrossHom (B₁ := CommAlgCat.of R₁ B₁) (B₂ := CommAlgCat.of R₂ B₂)
                ρR ρB hRB n y) := by
          apply (cotangentComplex_degreeIso R₂ (CommAlgCat.of R₂ B₂) n).toLinearEquiv.injective
          change (cotangentComplex_degreeIso R₂ (CommAlgCat.of R₂ B₂) n).hom _ =
            (cotangentComplex_degreeIso R₂ (CommAlgCat.of R₂ B₂) n).hom _
          rw [cotangentComplexCrossEquiv_neg_nat, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
          rfl
        rw [hrew]
        exact heq_y
      · have hz2 : IsZero ((cotangentComplex.{v, v} A₂ (CommAlgCat.of A₂ C₂)).X i) :=
          cotangentComplex_isZero_pos A₂ (CommAlgCat.of A₂ C₂) i (by omega)
        have : Subsingleton ((cotangentComplex.{v, v} A₂ (CommAlgCat.of A₂ C₂)).X i) :=
          ModuleCat.isZero_iff_subsingleton.mp hz2
        exact Subsingleton.elim _ _
    | add x y hx hy =>
      let L := (((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁ ≫ eTgt.hom).f i).hom
      let R := ((eSrc.hom ≫ (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂).f i).hom
      exact (L.map_add (ULift.up x) (ULift.up y)).trans
        ((congrArg₂ (· + ·) hx hy).trans (R.map_add (ULift.up x) (ULift.up y)).symm)
  have : F₁.PreservesHomology := inferInstance
  have : F₂.PreservesHomology := inferInstance
  have hArrow : Arrow.mk ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁) ≅
      Arrow.mk ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂) :=
    Arrow.isoMk eSrc eTgt hsq.symm
  refine ⟨fun (hqi : QuasiIso φ₁) => ?_, fun i (hepi : Epi (HomologicalComplex.homologyMap φ₁ i)) => ?_⟩
  · have : QuasiIso ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₁) := inferInstance
    have : QuasiIso ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map φ₂) :=
      (quasiIso_iff_of_arrow_mk_iso _ _ hArrow).mp inferInstance
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ₂ F₂).mp inferInstance
  · exact epi_homologyMap_of_map F₂ φ₂ i
      (epi_homologyMap_of_arrowIso hArrow i (epi_homologyMap_map F₁ φ₁ i hepi))

/-- Transport of `QuasiIso` for the algebraic fundamental composite
`L_{B/R} ⊗_B C ⟶ L_{C/R} ⟶ L_{C/A}` across compatible ring equivalences in arbitrary universes. -/
theorem quasiIso_fundamentalComplexMap_of_ringEquiv
    {R₁ A₁ B₁ C₁ : Type u} [CommRing R₁] [CommRing A₁] [CommRing B₁] [CommRing C₁]
    [Algebra R₁ A₁] [Algebra R₁ B₁] [Algebra R₁ C₁] [Algebra A₁ C₁] [Algebra B₁ C₁]
    [IsScalarTower R₁ A₁ C₁] [IsScalarTower R₁ B₁ C₁]
    {R₂ A₂ B₂ C₂ : Type v} [CommRing R₂] [CommRing A₂] [CommRing B₂] [CommRing C₂]
    [Algebra R₂ A₂] [Algebra R₂ B₂] [Algebra R₂ C₂] [Algebra A₂ C₂] [Algebra B₂ C₂]
    [IsScalarTower R₂ A₂ C₂] [IsScalarTower R₂ B₂ C₂]
    (ρR : R₁ ≃+* R₂) (ρA : A₁ ≃+* A₂) (ρB : B₁ ≃+* B₂) (ρC : C₁ ≃+* C₂)
    (hRA : ∀ r, ρA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (ρR r))
    (hRB : ∀ r, ρB (algebraMap R₁ B₁ r) = algebraMap R₂ B₂ (ρR r))
    (hAC : ∀ a, ρC (algebraMap A₁ C₁ a) = algebraMap A₂ C₂ (ρA a))
    (hBC : ∀ b, ρC (algebraMap B₁ C₁ b) = algebraMap B₂ C₂ (ρB b))
    (hqi : QuasiIso
      (cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
          (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
          (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
        cotangentComplexBaseRingMap R₁ A₁ C₁)) :
    QuasiIso
      (cotangentExtendScalarsComplexMap (A := R₂) (A' := R₂)
          (B := CommAlgCat.of R₂ B₂) (B' := CommAlgCat.of R₂ C₂)
          (IsScalarTower.toAlgHom R₂ B₂ C₂) ≫
        cotangentComplexBaseRingMap R₂ A₂ C₂) :=
  (fundamentalComplexMap_transport_of_ringEquiv ρR ρA ρB ρC hRA hRB hAC hBC).1 hqi

attribute [local instance 10000] HasDerivedCategory.standard in
/-- From invertibility of `Stacks.AlgebraicGeometry.Space.modelCotangentBaseChangeMap h`
on the `Type u` models, at any geometric point `w` of `W` the algebraic fundamental composite
on the four `etaleLocalRing`s (in `Type (u + 1)`) is a quasi-isomorphism. -/
theorem quasiIso_etaleLocalRing_fundamentalComplexMap_of_isIso_modelCotangentBaseChangeMap
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : AlgebraicGeometry.Scheme.{u}}
    {hS : B.Contains S}
    {X Y Z W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    {f : X ⟶ Z} {g : Y ⟶ Z} {p : W ⟶ X} {q : W ⟶ Y}
    (h : p ≫ f = q ≫ g)
    (hiso : IsIso (Stacks.AlgebraicGeometry.Space.modelCotangentBaseChangeMap h))
    (w : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS W.obj) :
    let Rw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj
      (Stacks.AlgebraicGeometry.Space.geometricPointMap g.hom
        (Stacks.AlgebraicGeometry.Space.geometricPointMap q.hom w))
    let Aw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Y.obj
      (Stacks.AlgebraicGeometry.Space.geometricPointMap q.hom w)
    let Bw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS X.obj
      (Stacks.AlgebraicGeometry.Space.geometricPointMap p.hom w)
    let Cw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS W.obj w
    letI : Algebra Rw Aw :=
      (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap Y.property g.hom
        (Stacks.AlgebraicGeometry.Space.geometricPointMap q.hom w)).toAlgebra
    letI : Algebra Rw Bw :=
      ((eqToHom (C := CommRingCat.{u + 1})
          (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj)
            (congrArg (fun k : W ⟶ Z => Stacks.AlgebraicGeometry.Space.geometricPointMap k.hom w)
              h.symm)) ≫
        CommRingCat.ofHom (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap X.property f.hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap p.hom w))).hom).toAlgebra
    letI : Algebra Aw Cw :=
      (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property q.hom w).toAlgebra
    letI : Algebra Bw Cw :=
      (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property p.hom w).toAlgebra
    letI : Algebra Rw Cw :=
      ((Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property q.hom w).comp
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap Y.property g.hom
          (Stacks.AlgebraicGeometry.Space.geometricPointMap q.hom w))).toAlgebra
    haveI : IsScalarTower Rw Aw Cw := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower Rw Bw Cw := IsScalarTower.of_algebraMap_eq fun r => by
      have hcomp1 := Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_comp W.property Y.property
        q.hom g.hom w
      have hcomp2 := Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_comp W.property X.property
        p.hom f.hom w
      have hcongr : ∀ {k₁ k₂ : W.obj ⟶ Z.obj} (hk : k₁ = k₂)
          (t : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj
            (Stacks.AlgebraicGeometry.Space.geometricPointMap k₁ w)),
          Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property k₁ w t =
            Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property k₂ w
              ((eqToHom (C := CommRingCat.{u + 1})
                (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj)
                  (congrArg (fun k : W.obj ⟶ Z.obj =>
                    Stacks.AlgebraicGeometry.Space.geometricPointMap k w) hk))).hom t) := by
        intro k₁ k₂ hk t; subst hk; rfl
      have hw_hom : q.hom ≫ g.hom = p.hom ≫ f.hom := congrArg (fun k : W ⟶ Z => k.hom) h.symm
      change Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property q.hom w
          (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap Y.property g.hom _ r) =
        Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property p.hom w
          (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap X.property f.hom _
            ((eqToHom (C := CommRingCat.{u + 1}) _).hom r))
      exact (RingHom.congr_fun hcomp1 r).trans
        ((hcongr hw_hom r).trans (RingHom.congr_fun hcomp2.symm _))
    QuasiIso
      (cotangentExtendScalarsComplexMap (A := Rw) (A' := Rw)
          (B := CommAlgCat.of Rw Bw) (B' := CommAlgCat.of Rw Cw)
          (IsScalarTower.toAlgHom Rw Bw Cw) ≫
        cotangentComplexBaseRingMap Rw Aw Cw) := by
  intro Rw Aw Bw Cw
  let : Algebra Rw Aw :=
    (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap Y.property g.hom
      (Stacks.AlgebraicGeometry.Space.geometricPointMap q.hom w)).toAlgebra
  let : Algebra Rw Bw :=
    ((eqToHom (C := CommRingCat.{u + 1})
        (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj)
          (congrArg (fun k : W ⟶ Z => Stacks.AlgebraicGeometry.Space.geometricPointMap k.hom w)
            h.symm)) ≫
      CommRingCat.ofHom (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap X.property f.hom
        (Stacks.AlgebraicGeometry.Space.geometricPointMap p.hom w))).hom).toAlgebra
  let : Algebra Aw Cw :=
    (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property q.hom w).toAlgebra
  let : Algebra Bw Cw :=
    (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property p.hom w).toAlgebra
  let : Algebra Rw Cw :=
    ((Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property q.hom w).comp
      (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap Y.property g.hom
        (Stacks.AlgebraicGeometry.Space.geometricPointMap q.hom w))).toAlgebra
  have : IsScalarTower Rw Aw Cw := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Rw Bw Cw := IsScalarTower.of_algebraMap_eq fun r => by
    have hcomp1 := Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_comp W.property Y.property
      q.hom g.hom w
    have hcomp2 := Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_comp W.property X.property
      p.hom f.hom w
    have hcongr : ∀ {k₁ k₂ : W.obj ⟶ Z.obj} (hk : k₁ = k₂)
        (t : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj
          (Stacks.AlgebraicGeometry.Space.geometricPointMap k₁ w)),
        Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property k₁ w t =
          Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property k₂ w
            ((eqToHom (C := CommRingCat.{u + 1})
              (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS Z.obj)
                (congrArg (fun k : W.obj ⟶ Z.obj =>
                  Stacks.AlgebraicGeometry.Space.geometricPointMap k w) hk))).hom t) := by
      intro k₁ k₂ hk t; subst hk; rfl
    have hw_hom : q.hom ≫ g.hom = p.hom ≫ f.hom := congrArg (fun k : W ⟶ Z => k.hom) h.symm
    change Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property q.hom w
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap Y.property g.hom _ r) =
      Stacks.AlgebraicGeometry.Space.etaleLocalRingMap W.property p.hom w
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap X.property f.hom _
          ((eqToHom (C := CommRingCat.{u + 1}) _).hom r))
    exact (RingHom.congr_fun hcomp1 r).trans
      ((hcongr hw_hom r).trans (RingHom.congr_fun hcomp2.symm _))
  -- Step 1: Take a distinguished cone `M` of `modelCotangentBaseChangeMap h`; since it is an iso, `IsZero M`.
  obtain ⟨M, β, γ, hT⟩ :=
    Pretriangulated.distinguished_cocone_triangle
      (Stacks.AlgebraicGeometry.Space.modelCotangentBaseChangeMap h)
  have hMzero : IsZero M := (Triangle.isZero₃_iff_isIso₁ _ hT).2 hiso
  let Φ := Stacks.AlgebraicGeometry.Space.modelSitePoint B S hS W w
  let g_tw := Stacks.AlgebraicGeometry.RingedToposHom.towerBaseMap.{u, u, u, u, u, u, u, u + 1, u}
      (Stacks.AlgebraicGeometry.Space.modelRingedToposHom f)
      (Stacks.AlgebraicGeometry.Space.modelPullbackHom p)
  let h_tw := (Stacks.AlgebraicGeometry.Space.modelPullbackHom p).fSharpInverseImage
  let a_tw := Stacks.AlgebraicGeometry.Space.modelSquareBaseMap f g p q h
  let hsq_tw := Stacks.AlgebraicGeometry.Space.sq_modelSquareBaseMap h
  -- Step 2: Apply `exists_distTriang_derivedModuleFiber_fundamental` to get a distinguished triangle on the model stalks.
  obtain ⟨b', e', hC⟩ :=
    Stacks.CategoryTheory.Sheaf.exists_distTriang_derivedModuleFiber_fundamental
      (Stacks.AlgebraicGeometry.Space.modelTopos W).J Φ g_tw h_tw a_tw hsq_tw _
      (Stacks.CategoryTheory.Sheaf.isPointStalkBaseMap_squareCotangentComplexMap
        (Stacks.AlgebraicGeometry.Space.modelTopos W).J Φ a_tw hsq_tw)
      (Stacks.AlgebraicGeometry.RingedToposHom.derivedPullbackCotangentComplexIso.{u, u, u, u, u, u, u, u + 1, u}
        (Stacks.AlgebraicGeometry.Space.modelRingedToposHom f)
        (Stacks.AlgebraicGeometry.Space.modelPullbackHom p))
      hT
  have hConeZero :
      IsZero ((Stacks.derivedModuleFiber Φ (Stacks.AlgebraicGeometry.Space.modelTopos W).O).obj M) :=
    (Stacks.derivedModuleFiber Φ (Stacks.AlgebraicGeometry.Space.modelTopos W).O).map_isZero hMzero
  -- Step 3: Name the four model stalks and their algebra instances FIRST.
  let Rm := (Φ.presheafFiber (A := CommRingCat.{u})).obj
    ((Stacks.AlgebraicGeometry.Space.modelPullbackHom p).toToposHom.inverseImageRing.obj
      ((Stacks.Sheaves.ToposPushforward.inverseImageCommRingFunctor.{u, u, u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.modelRingedToposHom f).toToposHom).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Z).O)).obj
  let Am := (Φ.presheafFiber (A := CommRingCat.{u})).obj
    ((Stacks.Sheaves.ToposPushforward.inverseImageCommRingFunctor.{u, u, u, u, u, u + 1}
      (Stacks.AlgebraicGeometry.Space.modelRingedToposHom q).toToposHom).obj
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y).O).obj
  let Bm := (Φ.presheafFiber (A := CommRingCat.{u})).obj
    ((Stacks.AlgebraicGeometry.Space.modelPullbackHom p).toToposHom.inverseImageRing.obj
      (Stacks.AlgebraicGeometry.Space.modelTopos X).O).obj
  let Cm := (Φ.presheafFiber (A := CommRingCat.{u})).obj
    (Stacks.AlgebraicGeometry.Space.modelTopos W).O.obj
  let : Algebra Rm Bm := ((Φ.presheafFiber (A := CommRingCat.{u})).map g_tw.hom).hom.toAlgebra
  let : Algebra Bm Cm := ((Φ.presheafFiber (A := CommRingCat.{u})).map h_tw.hom).hom.toAlgebra
  let : Algebra Rm Cm := ((Φ.presheafFiber (A := CommRingCat.{u})).map (g_tw ≫ h_tw).hom).hom.toAlgebra
  have : IsScalarTower Rm Bm Cm := Stacks.CategoryTheory.Sheaf.isScalarTower_pointStalk
    (Stacks.AlgebraicGeometry.Space.modelTopos W).J Φ g_tw h_tw
  let : Algebra Rm Am := ((Φ.presheafFiber (A := CommRingCat.{u})).map a_tw.hom).hom.toAlgebra
  let : Algebra Am Cm := ((Φ.presheafFiber (A := CommRingCat.{u})).map
    (Stacks.AlgebraicGeometry.Space.modelRingedToposHom q).fSharpInverseImage.hom).hom.toAlgebra
  have : IsScalarTower Rm Am Cm := Stacks.CategoryTheory.Sheaf.isScalarTower_pointStalk_base
    (Stacks.AlgebraicGeometry.Space.modelTopos W).J Φ g_tw h_tw a_tw hsq_tw
  have hFundIso : IsIso (fundamentalMor₁.{u} Rm Bm Cm ≫ fundamentalMor₂.{u} Rm Am Cm) :=
    (Triangle.isZero₃_iff_isIso₁ _ hC).1 hConeZero
  let φm := cotangentExtendScalarsComplexMap (A := Rm) (A' := Rm)
      (B := CommAlgCat.of Rm Bm) (B' := CommAlgCat.of Rm Cm)
      (IsScalarTower.toAlgHom Rm Bm Cm) ≫
    cotangentComplexBaseRingMap Rm Am Cm
  have hQiso : IsIso (DerivedCategory.Q.map φm) := by
    have hcomp : fundamentalMor₁.{u} Rm Bm Cm ≫ fundamentalMor₂.{u} Rm Am Cm =
        (cotangentComplexDerivedBaseChangeTermwiseIso Rm (CommAlgCat.of Rm Bm) Cm).hom ≫
          DerivedCategory.Q.map φm := by
      simp only [fundamentalMor₁, fundamentalMor₂, φm, Category.assoc]
      exact congrArg
        ((cotangentComplexDerivedBaseChangeTermwiseIso Rm (CommAlgCat.of Rm Bm) Cm).hom ≫ ·)
        (DerivedCategory.Q.map_comp
          (cotangentExtendScalarsComplexMap (A := Rm) (A' := Rm)
            (B := CommAlgCat.of Rm Bm) (B' := CommAlgCat.of Rm Cm)
            (IsScalarTower.toAlgHom Rm Bm Cm))
          (cotangentComplexBaseRingMap Rm Am Cm)).symm
    rw [hcomp] at hFundIso
    exact IsIso.of_isIso_comp_left
      (cotangentComplexDerivedBaseChangeTermwiseIso Rm (CommAlgCat.of Rm Bm) Cm).hom
      (DerivedCategory.Q.map φm)
  have hqim : QuasiIso φm := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hHi : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} Cm) i).map
        (DerivedCategory.Q.map φm)) := inferInstance
    exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} Cm) i) φm).mp hHi
  exact quasiIso_fundamentalComplexMap_of_ringEquiv
    (Stacks.AlgebraicGeometry.Space.modelTowerBaseStalkEquiv w h)
    (Stacks.AlgebraicGeometry.Space.modelInverseImageStalkEquiv w q)
    (Stacks.AlgebraicGeometry.Space.modelPullbackStalkEquiv w p)
    (Stacks.AlgebraicGeometry.Space.modelStructureStalkEquiv w)
    (fun r => Stacks.AlgebraicGeometry.Space.modelSquareBaseMap_presheafFiber_apply w h r)
    (fun r => Stacks.AlgebraicGeometry.Space.towerBaseMap_presheafFiber_apply w h r)
    (fun a => Stacks.AlgebraicGeometry.Space.modelRingedToposHom_fSharpInverseImage_presheafFiber_apply w a)
    (fun b => Stacks.AlgebraicGeometry.Space.modelPullbackHom_fSharpInverseImage_presheafFiber_apply w b)
    hqim

end HodgeAtoms.Stack

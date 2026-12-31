module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Mul

public section

universe u v w

open CategoryTheory
open CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- The determinant pairing on the `n`th exterior powers induced by a pairing `b` of presheaves of
modules: on each object it sends a pair of pure wedges to the determinant of the values of `b`. -/
@[blueprint "presheaf_determinant_pairing_hom"]
noncomputable def presheafDeterminantPairing
    {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (P Q : PresheafOfModulesOfCommRing.{u} R) (n : ℕ)
    (b : P ⊗ Q ⟶ PresheafOfModulesOfCommRing.unit R) :
    (PresheafOfModulesOfCommRing.exteriorPower (R := R) n).obj P ⊗
        (PresheafOfModulesOfCommRing.exteriorPower (R := R) n).obj Q ⟶
      PresheafOfModulesOfCommRing.unit R := by
  classical
  -- Module-level determinant formula for a bilinear pairing.
  have key : ∀ {S : Type u} [CommRing S] {M N : Type u} [AddCommGroup M] [Module S M]
      [AddCommGroup N] [Module S N] (φ : M →ₗ[S] N →ₗ[S] S)
      (x : Fin n → M) (y : Fin n → N),
      exteriorPower.pairingDual S N n
          (exteriorPower.map n φ (exteriorPower.ιMulti S n x))
          (exteriorPower.ιMulti S n y) =
        Matrix.det (Matrix.of fun i j => φ (x j) (y i)) := by
    intro S _ M N _ _ _ _ φ x y
    simp
  refine PresheafOfModulesOfCommRing.homMk (fun U ↦
    @ModuleCat.ofHom ↥(R.obj U) _ _ ↥(R.obj U) _ _ _ _ (TensorProduct.lift
      ((exteriorPower.pairingDual ↥(R.obj U) ↥(Q.obj U) n).comp
        (exteriorPower.map n
          (LinearMap.mk₂ ↥(R.obj U)
            (fun p q ↦ show ↥(R.obj U) from b.app' U (p ⊗ₜ q))
            (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' U).hom _ _)
            (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' U).hom _ _)
            (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' U).hom _ _)
            (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' U).hom _ _))))))
    (fun {X Y} f ↦ ?_)
  refine ModuleCat.exteriorPower.tensor_hom_ext fun x y ↦ ?_
  have h1 : ((PresheafOfModulesOfCommRing.exteriorPower n).obj P ⊗
        (PresheafOfModulesOfCommRing.exteriorPower n).obj Q).map f
      (ModuleCat.exteriorPower.mk x ⊗ₜ ModuleCat.exteriorPower.mk y) =
    (show TensorProduct ↥(R.obj Y) ↥(⋀[↥(R.obj Y)]^n ↥(P.obj Y)) ↥(⋀[↥(R.obj Y)]^n ↥(Q.obj Y)) from
      ModuleCat.exteriorPower.mk (fun j ↦ P.map f (x j)) ⊗ₜ
        ModuleCat.exteriorPower.mk (fun j ↦ Q.map f (y j))) := by
    refine (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul f _ _).trans ?_
    rw [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk,
      PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
    rfl
  have hL : ConcreteCategory.hom
        (((PresheafOfModulesOfCommRing.exteriorPower n).obj P ⊗
            (PresheafOfModulesOfCommRing.exteriorPower n).obj Q).map f ≫
          (ModuleCat.restrictScalars (CommRingCat.Hom.hom (R.map f))).map
            (@ModuleCat.ofHom ↥(R.obj Y) _ (TensorProduct ↥(R.obj Y) ↥(⋀[↥(R.obj Y)]^n ↥(P.obj Y)) ↥(⋀[↥(R.obj Y)]^n ↥(Q.obj Y))) ↥(R.obj Y) _ _ _ _ (TensorProduct.lift
              ((exteriorPower.pairingDual ↥(R.obj Y) ↥(Q.obj Y) n).comp
                (exteriorPower.map n
                  (LinearMap.mk₂ ↥(R.obj Y)
                    (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
                    (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
                    (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
                    (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
                    (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)))))))
              (ModuleCat.exteriorPower.mk x ⊗ₜ ModuleCat.exteriorPower.mk y) =
    (@ModuleCat.ofHom ↥(R.obj Y) _ (TensorProduct ↥(R.obj Y) ↥(⋀[↥(R.obj Y)]^n ↥(P.obj Y)) ↥(⋀[↥(R.obj Y)]^n ↥(Q.obj Y))) ↥(R.obj Y) _ _ _ _ (TensorProduct.lift
        ((exteriorPower.pairingDual ↥(R.obj Y) ↥(Q.obj Y) n).comp
          (exteriorPower.map n
            (LinearMap.mk₂ ↥(R.obj Y)
              (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
              (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
              (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _))))))
      (ModuleCat.exteriorPower.mk (fun j ↦ P.map f (x j)) ⊗ₜ
        ModuleCat.exteriorPower.mk (fun j ↦ Q.map f (y j))) := by
      show ((ModuleCat.restrictScalars (CommRingCat.Hom.hom (R.map f))).map
          (@ModuleCat.ofHom ↥(R.obj Y) _ (TensorProduct ↥(R.obj Y) ↥(⋀[↥(R.obj Y)]^n ↥(P.obj Y)) ↥(⋀[↥(R.obj Y)]^n ↥(Q.obj Y))) ↥(R.obj Y) _ _ _ _ (TensorProduct.lift
            ((exteriorPower.pairingDual ↥(R.obj Y) ↥(Q.obj Y) n).comp
              (exteriorPower.map n
                (LinearMap.mk₂ ↥(R.obj Y)
                  (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
                  (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
                  (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
                  (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
                  (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)))))))
        (((PresheafOfModulesOfCommRing.exteriorPower n).obj P ⊗
            (PresheafOfModulesOfCommRing.exteriorPower n).obj Q).map f
          (ModuleCat.exteriorPower.mk x ⊗ₜ ModuleCat.exteriorPower.mk y)) =
      (@ModuleCat.ofHom ↥(R.obj Y) _ (TensorProduct ↥(R.obj Y) ↥(⋀[↥(R.obj Y)]^n ↥(P.obj Y)) ↥(⋀[↥(R.obj Y)]^n ↥(Q.obj Y))) ↥(R.obj Y) _ _ _ _ (TensorProduct.lift
        ((exteriorPower.pairingDual ↥(R.obj Y) ↥(Q.obj Y) n).comp
          (exteriorPower.map n
            (LinearMap.mk₂ ↥(R.obj Y)
              (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
              (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
              (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _))))))
        (ModuleCat.exteriorPower.mk (fun j ↦ P.map f (x j)) ⊗ₜ
          ModuleCat.exteriorPower.mk (fun j ↦ Q.map f (y j)))
      rw [h1]
      exact ModuleCat.restrictScalars.map_apply _ _ _
  have hY :
    (@ModuleCat.ofHom ↥(R.obj Y) _ (TensorProduct ↥(R.obj Y) ↥(⋀[↥(R.obj Y)]^n ↥(P.obj Y)) ↥(⋀[↥(R.obj Y)]^n ↥(Q.obj Y))) ↥(R.obj Y) _ _ _ _ (TensorProduct.lift
        ((exteriorPower.pairingDual ↥(R.obj Y) ↥(Q.obj Y) n).comp
          (exteriorPower.map n
            (LinearMap.mk₂ ↥(R.obj Y)
              (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
              (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
              (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _))))))
      (ModuleCat.exteriorPower.mk (fun j ↦ P.map f (x j)) ⊗ₜ
        ModuleCat.exteriorPower.mk (fun j ↦ Q.map f (y j))) =
    Matrix.det (fun i j ↦ show ↥(R.obj Y) from
          b.app' Y (P.map f (x i) ⊗ₜ Q.map f (y j))) := by
      show exteriorPower.pairingDual ↥(R.obj Y) ↥(Q.obj Y) n
          (exteriorPower.map n
            (LinearMap.mk₂ ↥(R.obj Y)
              (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
              (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
              (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
              (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _))
            (ModuleCat.exteriorPower.mk (fun j ↦ P.map f (x j))))
          (ModuleCat.exteriorPower.mk (fun j ↦ Q.map f (y j))) = _
      refine (key
        (LinearMap.mk₂ ↥(R.obj Y)
          (fun p q ↦ show ↥(R.obj Y) from b.app' Y (p ⊗ₜ q))
          (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' Y).hom _ _)
          (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _)
          (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' Y).hom _ _)
          (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' Y).hom _ _))
        (fun j ↦ P.map f (x j)) (fun j ↦ Q.map f (y j))).trans ?_
      rw [← Matrix.det_transpose]
      congr 1
  have hdet :
    Matrix.det (fun i j ↦ show ↥(R.obj Y) from
          b.app' Y (P.map f (x i) ⊗ₜ Q.map f (y j))) =
    (CommRingCat.Hom.hom (R.map f)) (Matrix.det (fun i j ↦
          show ↥(R.obj X) from b.app' X (x i ⊗ₜ y j))) := by
      refine Eq.trans ?_ (RingHom.map_det (CommRingCat.Hom.hom (R.map f)) (fun i j ↦ show ↥(R.obj X) from b.app' X (x i ⊗ₜ y j))).symm
      congr 1
      ext i j
      exact PresheafOfModulesOfCommRing.naturality_apply b f (x i ⊗ₜ y j)
  have hX :
    (CommRingCat.Hom.hom (R.map f)) (Matrix.det (fun i j ↦
          show ↥(R.obj X) from b.app' X (x i ⊗ₜ y j))) =
    ConcreteCategory.hom
          ((@ModuleCat.ofHom ↥(R.obj X) _ (TensorProduct ↥(R.obj X) ↥(⋀[↥(R.obj X)]^n ↥(P.obj X)) ↥(⋀[↥(R.obj X)]^n ↥(Q.obj X))) ↥(R.obj X) _ _ _ _ (TensorProduct.lift
            ((exteriorPower.pairingDual ↥(R.obj X) ↥(Q.obj X) n).comp
              (exteriorPower.map n
                (LinearMap.mk₂ ↥(R.obj X)
                  (fun p q ↦ show ↥(R.obj X) from b.app' X (p ⊗ₜ q))
                  (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' X).hom _ _)
                  (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' X).hom _ _)
                  (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' X).hom _ _)
                  (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' X).hom _ _)))))) ≫
            (PresheafOfModulesOfCommRing.unit R).map f)
        (ModuleCat.exteriorPower.mk x ⊗ₜ ModuleCat.exteriorPower.mk y) := by
      show (CommRingCat.Hom.hom (R.map f)) (Matrix.det (fun i j ↦
            show ↥(R.obj X) from b.app' X (x i ⊗ₜ y j))) =
          (CommRingCat.Hom.hom (R.map f))
            (exteriorPower.pairingDual ↥(R.obj X) ↥(Q.obj X) n
              (exteriorPower.map n
                (LinearMap.mk₂ ↥(R.obj X)
                  (fun p q ↦ show ↥(R.obj X) from b.app' X (p ⊗ₜ q))
                  (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' X).hom _ _)
                  (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' X).hom _ _)
                  (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' X).hom _ _)
                  (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' X).hom _ _))
                (ModuleCat.exteriorPower.mk x))
              (ModuleCat.exteriorPower.mk y))
      congr 1
      refine ((key
        (LinearMap.mk₂ ↥(R.obj X)
          (fun p q ↦ show ↥(R.obj X) from b.app' X (p ⊗ₜ q))
          (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' X).hom _ _)
          (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' X).hom _ _)
          (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' X).hom _ _)
          (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' X).hom _ _))
        x y).trans ?_).symm
      rw [← Matrix.det_transpose]
      congr 1
  exact hL.trans (hY.trans (hdet.trans hX))

/-- On pure wedges the determinant pairing is the determinant of the matrix of values of `b`. -/
@[blueprint "presheaf_determinant_pairing_hom_apply"]
theorem presheafDeterminantPairing_app'
    {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    (P Q : PresheafOfModulesOfCommRing.{u} R) (n : ℕ)
    (b : P ⊗ Q ⟶ PresheafOfModulesOfCommRing.unit R)
    (U : Cᵒᵖ) (x : Fin n → P.obj U) (y : Fin n → Q.obj U) :
    (presheafDeterminantPairing P Q n b).app' U
        (ModuleCat.exteriorPower.mk x ⊗ₜ ModuleCat.exteriorPower.mk y) =
      Matrix.det (fun i j =>
        (show R.obj U from b.app' U (x i ⊗ₜ y j))) := by
  classical
  -- Module-level determinant formula for a bilinear pairing.
  have key : ∀ {S : Type u} [CommRing S] {M N : Type u} [AddCommGroup M] [Module S M]
      [AddCommGroup N] [Module S N] (φ : M →ₗ[S] N →ₗ[S] S)
      (x : Fin n → M) (y : Fin n → N),
      exteriorPower.pairingDual S N n
          (exteriorPower.map n φ (exteriorPower.ιMulti S n x))
          (exteriorPower.ιMulti S n y) =
        Matrix.det (Matrix.of fun i j => φ (x j) (y i)) := by
    intro S _ M N _ _ _ _ φ x y
    simp
  show exteriorPower.pairingDual ↥(R.obj U) ↥(Q.obj U) n
      (exteriorPower.map n
        (LinearMap.mk₂ ↥(R.obj U)
          (fun p q ↦ show ↥(R.obj U) from b.app' U (p ⊗ₜ q))
          (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' U).hom _ _)
          (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' U).hom _ _)
          (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' U).hom _ _)
          (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' U).hom _ _)) (ModuleCat.exteriorPower.mk x))
      (ModuleCat.exteriorPower.mk y) = _
  refine (key
    (LinearMap.mk₂ ↥(R.obj U)
      (fun p q ↦ show ↥(R.obj U) from b.app' U (p ⊗ₜ q))
      (by intro p p' q; rw [TensorProduct.add_tmul]; exact map_add (b.app' U).hom _ _)
      (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' U).hom _ _)
      (by intro p q q'; rw [TensorProduct.tmul_add]; exact map_add (b.app' U).hom _ _)
      (by intro a p q; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; exact map_smul (b.app' U).hom _ _)) x y).trans ?_
  rw [← Matrix.det_transpose]
  congr 1

end HodgeAtoms

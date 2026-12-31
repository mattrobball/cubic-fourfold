module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Basic.Finite.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import all HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

universe u

variable (R : Type u) [CommRing R] (j : Type u) [Finite j]

/-- The inverse of splitTorusOverSpecIso, followed by the projection from the
base-changed torus to the integral torus and the identification of the integral
torus scheme with the spectrum of its coordinate ring, is the identification of
the torus over Spec R with that spectrum followed by Spec of the coefficient
base-change ring homomorphism on monomials. -/
theorem splitTorusOverSpecIso_inv_fst_eqToHom :
    (splitTorusOverSpecIso R j).inv.hom.hom.left ≫
      pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
        (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
        (TauCeti.SplitTorus.characterGroup j)) =
    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup j)) ≫
      Spec.map (CommRingCat.ofHom
        (MonoidAlgebra.mapRingHom _
          ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))) := by
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hf : specULiftZIsTerminal.from (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)) :=
    specULiftZIsTerminal.hom_ext _ _
  let pullbackTorus (f : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (ULift.{u} ℤ))) :=
    (Over.pullback f).mapGrp.obj (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j)
  let e0 : splitTorusOver (Spec (CommRingCat.of R)) j ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j) :=
    eqToIso (congrArg pullbackTorus hf)
  let e0' : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j) ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
          (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j)).obj)) :=
    eqToIso (congrArg
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
      (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
        (TauCeti.SplitTorus.characterGroup j)))
  let e1 := TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := ULift.{u} ℤ) (S := R)
    (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
      (TauCeti.SplitTorus.characterGroup j)).obj
  let e2 := (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
    (TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso
      (ULift.{u} ℤ) R (TauCeti.SplitTorus.characterGroup j)).symm.op
  let e3 : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (.op (TauCeti.DiagonalizableGroup.coordinateRing R
          (TauCeti.SplitTorus.characterGroup j)).obj) ≅
      TauCeti.SplitTorus.groupScheme R j :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def R
      (TauCeti.SplitTorus.characterGroup j)).symm
  have hdecomp : splitTorusOverSpecIso R j =
      e0 ≪≫ e0' ≪≫ e1 ≪≫ e2 ≪≫ e3 := rfl
  rw [hdecomp]
  have eqinv : ∀ {X Y : Grp (Over (Spec (CommRingCat.of R)))} (h : X = Y),
      (eqToIso h).inv = eqToHom h.symm := fun _ => rfl
  have eqirrel : ∀ {X Y : Scheme.{u}} (h1 h2 : X = Y),
      eqToHom h1 = eqToHom h2 := by
    intro X Y h1 h2
    cases h1
    cases h2
    rfl
  have hc1 : e3.inv.hom.hom.left =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
        (TauCeti.SplitTorus.characterGroup j)) := by
    have h1 : e3.inv =
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_def R
          (TauCeti.SplitTorus.characterGroup j)) := rfl
    rw [h1, TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left]
    exact eqirrel _ _
  have hc2 : e2.inv.hom.hom.left =
      Spec.map (CommRingCat.ofHom
        (MonoidAlgebra.scalarTensorBialgEquiv (ULift.{u} ℤ) R
          (G := ↑(TauCeti.SplitTorus.characterGroup j))).toAlgEquiv.toAlgHom.toRingHom) := by
    show ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
      (TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso
        (ULift.{u} ℤ) R (TauCeti.SplitTorus.characterGroup j)).symm.op).inv.hom.hom.left = _
    simp
    congr 1
  have hc2comb : e2.inv.hom.hom.left ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) =
      Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _ ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))) := by
    have hring : (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom) ≫
        CommRingCat.ofHom
          (MonoidAlgebra.scalarTensorBialgEquiv (ULift.{u} ℤ) R
            (G := ↑(TauCeti.SplitTorus.characterGroup j))).toAlgEquiv.toAlgHom.toRingHom) =
        CommRingCat.ofHom (MonoidAlgebra.mapRingHom _ ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)) := by
      rw [← CommRingCat.ofHom_comp]
      congr 1
      apply MonoidAlgebra.ringHom_ext
      · intro r
        simp [MonoidAlgebra.scalarTensorBialgEquiv_tmul]
        rfl
      · intro m
        simp [MonoidAlgebra.scalarTensorBialgEquiv_tmul]
    convert (Spec.map_comp _ _).symm.trans (congrArg Spec.map hring) using 2
    exact Iff.rfl
  have hc4 : e0'.inv.hom.hom.left =
      eqToHom (congrArg
        (fun K : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) =>
          ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj K).X.left)
        (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup j))).symm := by
    have h1 : e0'.inv =
        eqToHom (congrArg
          (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
          (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j))).symm := rfl
    rw [h1, TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left]
  have key4 : ∀ {X Y : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))} (h : X = Y)
      (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)))
      {W : Scheme.{u}} (h2 : X.X.left = W),
      eqToHom (congrArg
          (fun K => ((Over.pullback f).mapGrp.obj K).X.left) h).symm ≫
        pullback.fst X.X.hom f ≫ eqToHom h2 =
      pullback.fst Y.X.hom f ≫
        eqToHom ((congrArg (fun K : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) =>
            K.X.left) h).symm.trans h2) := by
    intro X Y h f W h2
    subst h
    simp
    congr 1
  have hc5key : ∀ {f g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))}
      (h : f = g) (X : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))),
      (eqToIso (congrArg (fun f => (Over.pullback f).mapGrp.obj X) h)).inv.hom.hom.left ≫
        pullback.fst X.X.hom f = pullback.fst X.X.hom g := by
    intro f g h X
    subst h
    simp
    exact Category.id_comp _
  have hc5 : e0.inv.hom.hom.left ≫
        pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
          (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) =
      pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))) :=
    hc5key hf _
  have hc3 : e1.inv.hom.hom.left ≫
        pullback.fst
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
            (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j)).obj)).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) := by
    have h1 : e1.inv.hom.hom.left =
        (pullbackSymmetry _ _ ≪≫
          pullbackSpecIso' (ULift.{u} ℤ) R
            (MonoidAlgebra (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j))).inv :=
      TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_inv_hom_hom_left _
    exact (congrArg (· ≫ pullback.fst
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
          (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j)).obj)).X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))))
        (h1.trans (Iso.trans_inv _ _))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun φ => (pullbackSpecIso' (ULift.{u} ℤ) R
            (MonoidAlgebra (ULift.{u} ℤ)
              ↑(TauCeti.SplitTorus.characterGroup j))).inv ≫ φ)
            (pullbackSymmetry_inv_comp_fst _ _)).trans
          (pullbackSpecIso_inv_snd (ULift.{u} ℤ) R
            (MonoidAlgebra (ULift.{u} ℤ)
              ↑(TauCeti.SplitTorus.characterGroup j)))))
  have hc3' : e1.inv.hom.hom.left ≫
        pullback.fst
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
            (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j)).obj)).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))) ≫
        eqToHom ((congrArg
            (fun K : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) => K.X.left)
            (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j))).symm.trans
          (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) := by
    have h3id : eqToHom ((congrArg
          (fun K : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) => K.X.left)
          (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j))).symm.trans
        (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup j))) = 𝟙 _ :=
      eqirrel _ (rfl :
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
          (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j)).obj)).X.left =
        Spec (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup j))))
    have hassoc : (e1.inv.hom.hom.left ≫
          pullback.fst
            ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
              (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup j)).obj)).X.hom
            (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))) ≫
          eqToHom ((congrArg
              (fun K : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) => K.X.left)
              (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup j))).symm.trans
            (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j))) =
        e1.inv.hom.hom.left ≫
          pullback.fst
            ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
              (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup j)).obj)).X.hom
            (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))) ≫
          eqToHom ((congrArg
              (fun K : Grp (Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) => K.X.left)
              (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup j))).symm.trans
            (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j))) :=
      Category.assoc _ _ _
    rw [← hassoc, hc3, h3id]
    exact Category.comp_id _
  have hc345 : e1.inv.hom.hom.left ≫ e0'.inv.hom.hom.left ≫
        e0.inv.hom.hom.left ≫
        pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
          (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup j)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) := by
    have hc5' : e0.inv.hom.hom.left ≫
          pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
            (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j)) =
        pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
            (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))) ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j)) := by
      have hassoc : (e0.inv.hom.hom.left ≫
            pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
              (specULiftZIsTerminal.from (Spec (CommRingCat.of R)))) ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j)) =
          e0.inv.hom.hom.left ≫
            pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
              (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
              (TauCeti.SplitTorus.characterGroup j)) :=
        Category.assoc _ _ _
      rw [← hassoc, hc5]
      exact Eq.refl _
    rw [hc4, hc5']
    exact (congrArg (fun φ => e1.inv.hom.hom.left ≫ φ)
      (key4 (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
        (TauCeti.SplitTorus.characterGroup j))
        (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))
        (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup j)))).trans hc3'
  calc (splitTorusOverSpecIso R j).inv.hom.hom.left ≫
        pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
          (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup j))
      = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup j)) ≫
          e2.inv.hom.hom.left ≫ e1.inv.hom.hom.left ≫ e0'.inv.hom.hom.left ≫
          e0.inv.hom.hom.left ≫
          pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) j).X.hom
            (specULiftZIsTerminal.from (Spec (CommRingCat.of R))) ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup j)) := by
        rw [hdecomp]
        simp only [Iso.trans_inv, Grp.comp_hom_hom, Over.comp_left, hc1]
        exact Eq.refl _
    _ = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup j)) ≫
          e2.inv.hom.hom.left ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) := by
        rw [hc345]
        exact Eq.refl _
    _ = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup j)) ≫
          Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapRingHom _ ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom))) :=
        congrArg (fun φ => eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup j)) ≫ φ) hc2comb

end HodgeAtoms

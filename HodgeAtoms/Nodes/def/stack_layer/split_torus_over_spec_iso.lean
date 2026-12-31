module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Over an affine base `Spec R`, the base-changed split torus `splitTorusOver (Spec R) ι` is
canonically isomorphic as a group scheme over `Spec R` to `TauCeti.SplitTorus.groupScheme R ι`. -/
@[blueprint "split_torus_over_spec_iso"]
noncomputable def splitTorusOverSpecIso (R : Type u) [CommRing R] (ι : Type u) [Finite ι] :
    splitTorusOver (Spec (CommRingCat.of R)) ι ≅
      TauCeti.SplitTorus.groupScheme R ι := by
  letI : Algebra (ULift.{u} ℤ) R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hf : specULiftZIsTerminal.from (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)) :=
    specULiftZIsTerminal.hom_ext _ _
  let pullbackTorus (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))) :=
    (Over.pullback f).mapGrp.obj (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι)
  let e0 : splitTorusOver (Spec (CommRingCat.of R)) ι ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι) :=
    eqToIso (congrArg pullbackTorus hf)
  let e0' : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι) ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
          (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup ι)).obj)) :=
    eqToIso (congrArg
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
      (TauCeti.DiagonalizableGroup.groupScheme_def (ULift.{u} ℤ)
        (TauCeti.SplitTorus.characterGroup ι)))
  let e1 : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).mapGrp.obj
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
          (.op (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup ι)).obj)) ≅
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (.op (TauCeti.CommHopfAlgCat.baseChange (K := R)
          (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup ι)).obj)) :=
    TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := ULift.{u} ℤ) (S := R)
      (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
        (TauCeti.SplitTorus.characterGroup ι)).obj
  let e2 : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (.op (TauCeti.CommHopfAlgCat.baseChange (K := R)
          (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup ι)).obj)) ≅
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (.op (TauCeti.DiagonalizableGroup.coordinateRing R
          (TauCeti.SplitTorus.characterGroup ι)).obj) :=
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
      (TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso
        (ULift.{u} ℤ) R (TauCeti.SplitTorus.characterGroup ι)).symm.op
  let e3 : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (.op (TauCeti.DiagonalizableGroup.coordinateRing R
          (TauCeti.SplitTorus.characterGroup ι)).obj) ≅
      TauCeti.SplitTorus.groupScheme R ι :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def R
      (TauCeti.SplitTorus.characterGroup ι)).symm
  exact e0 ≪≫ e0' ≪≫ e1 ≪≫ e2 ≪≫ e3

end HodgeAtoms

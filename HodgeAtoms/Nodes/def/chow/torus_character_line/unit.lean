module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup

namespace HodgeAtoms.Stack

universe u

variable {R : Type u} [CommRing R] [Algebra (ULift.{u} ℤ) R]

private theorem pointsHom_single {T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (p : T ⟶ (multiplicativeGroupScheme (ULift.{u} ℤ)).X) :
    (torusPointsHom multiplicativeCharacterGroup p).hom
        (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1) =
      (multiplicativeGroupSchemePointsAlgΓMulEquiv T p).val :=
  (pointsHom_hom_apply multiplicativeCharacterGroup p _).trans
    (((congrArg Units.val (multiplicativeGroupSchemePointsAlgΓMulEquiv_apply p)).trans
      (schemePointsAlgΓMulEquiv_apply_coe multiplicativeCharacterGroup p _)).symm)

private theorem affine_single (q : (Spec (CommRingCat.of R)).asOver
      (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶ (multiplicativeGroupScheme (ULift.{u} ℤ)).X) :
    (groupSchemePointsMulEquiv (R := ULift.{u} ℤ) (A := R) multiplicativeCharacterGroup q).ofConv
        (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1) =
      (multiplicativeGroupSchemePointsMulEquiv (R := ULift.{u} ℤ) (A := R) q).val :=
  ((congrArg Units.val
    (multiplicativeGroupSchemePointsMulEquiv_apply (R := ULift.{u} ℤ) (A := R) q)).trans
    (schemePointsMulEquiv_apply_coe multiplicativeCharacterGroup q _)).symm

/-- The unit formula: the two readings of an affine multiplicative-group point agree. -/
theorem unit_formula (q : (Spec (CommRingCat.of R)).asOver
      (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶ (multiplicativeGroupScheme (ULift.{u} ℤ)).X) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (multiplicativeGroupSchemePointsAlgΓMulEquiv _ q).val =
      (multiplicativeGroupSchemePointsMulEquiv (R := ULift.{u} ℤ) (A := R) q).val :=
  (congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (pointsHom_single q)).symm.trans
    ((congrArg (fun f => f.hom (MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1))
      (pointsHom_affine (K := ULift.{u} ℤ) (A := R) multiplicativeCharacterGroup q)).trans (affine_single q))

end HodgeAtoms.Stack

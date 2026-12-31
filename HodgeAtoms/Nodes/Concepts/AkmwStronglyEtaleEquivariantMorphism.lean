module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- For affine varieties over an algebraically closed characteristic-zero field with
actions of the multiplicative group scheme and chosen affine good quotients, an
equivariant étale morphism is strongly étale when its induced quotient morphism is
étale and the canonical map to the pullback of the target along the source quotient
is an isomorphism.  This is the AKMW definition (arXiv:math/9904135v4, TeX
lines 1090-1100). -/
@[blueprint "change.008877a7cf542c0cd83e7013"]
def akmwStronglyEtaleEquivariantMorphism
    (K : Type u) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
    (V X QV QX : Over (Spec (CommRingCat.of K)))
    [IsAffine V.left] [IsIntegral V.left] [IsSeparated V.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    [IsAffine QV.left] [IsIntegral QV.left] [IsSeparated QV.hom]
    [LocallyOfFiniteType QV.hom] [QuasiCompact QV.hom]
    [IsAffine X.left] [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAffine QX.left] [IsIntegral QX.left] [IsSeparated QX.hom]
    [LocallyOfFiniteType QX.hom] [QuasiCompact QX.hom]
    (actV : ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X V)
    (qV : V ⟶ QV)
    (hqV : actV.smul ≫ qV =
      snd (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X V ≫ qV)
    (_hgoodV : affineGoodQuotient (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X V QV actV qV hqV)
    (actX : ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X X)
    (qX : X ⟶ QX)
    (hqX : actX.smul ≫ qX =
      snd (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X X ≫ qX)
    (_hgoodX : affineGoodQuotient (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X X QX actX qX hqX)
    (etaMap : V ⟶ X) (_hEtaEtale : Etale etaMap.left)
    (_hEtaEquivariant : IsModHom
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X etaMap) : Prop :=
  ∃ (etaBar : QV ⟶ QX)
    (hComm : qV ≫ etaBar = etaMap ≫ qX),
    Etale etaBar.left ∧
    IsIso (pullback.lift etaMap qV (hComm.symm)).left

end HodgeAtoms

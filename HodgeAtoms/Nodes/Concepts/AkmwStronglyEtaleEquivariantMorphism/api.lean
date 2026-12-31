module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.AkmwStronglyEtaleEquivariantMorphism
import all HodgeAtoms.Nodes.Concepts.AkmwStronglyEtaleEquivariantMorphism

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Constructor for strongly étale equivariant morphisms: an equivariant étale morphism
whose induced quotient morphism is étale and whose canonical map to the pullback is an
isomorphism is strongly étale. -/
theorem akmwStronglyEtaleEquivariantMorphism_of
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
    (hgoodV : affineGoodQuotient (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X V QV actV qV hqV)
    (actX : ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X X)
    (qX : X ⟶ QX)
    (hqX : actX.smul ≫ qX =
      snd (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X X ≫ qX)
    (hgoodX : affineGoodQuotient (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X X QX actX qX hqX)
    (etaMap : V ⟶ X) (hEtaEtale : Etale etaMap.left)
    (hEtaEquivariant : IsModHom
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X etaMap)
    (etaBar : QV ⟶ QX) (hComm : qV ≫ etaBar = etaMap ≫ qX)
    (hEtaleBar : Etale etaBar.left)
    (hIso : IsIso (pullback.lift etaMap qV (hComm.symm)).left) :
    akmwStronglyEtaleEquivariantMorphism K V X QV QX actV qV hqV hgoodV
      actX qX hqX hgoodX etaMap hEtaEtale hEtaEquivariant :=
  ⟨etaBar, hComm, hEtaleBar, hIso⟩

end HodgeAtoms

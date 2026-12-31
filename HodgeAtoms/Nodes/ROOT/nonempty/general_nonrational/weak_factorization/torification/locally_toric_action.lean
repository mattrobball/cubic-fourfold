module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_chart
public import HodgeAtoms.Nodes.Concepts.AkmwStronglyEtaleEquivariantMorphism
public import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The locally toric action conditions on one specified toric chart. -/
@[blueprint "locally_toric_action_on_chart"]
def locallyToricGmActionOnChart
    (K : Type u) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
    (W : Over (Spec (CommRingCat.of K)))
    [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    (actW : ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X W)
    (Q : Over (Spec (CommRingCat.of K))) (pi : W ⟶ Q)
    (p : W.left) (chart : HodgeAtoms.ToricChartAtPoint W p) : Prop :=
  let G : Over (Spec (CommRingCat.of K)) :=
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X
  letI : ModObj G W := actW
  IsAffine chart.V.toScheme ∧ IsAffine chart.X.X.left ∧
    pi.left ⁻¹' (pi.left '' (chart.V : Set W.left)) = (chart.V : Set W.left) ∧
    ∃ (sub : (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X ⟶
        (HodgeAtoms.splitTorusOver (Spec (CommRingCat.of K))
          (ULift.{u} (Fin chart.X.rank))).X),
      ∃ (hSubHom : IsMonHom sub) (_hSubMono : Mono sub),
      letI : IsMonHom sub := hSubHom
      let Tp : Over (Spec (CommRingCat.of K)) :=
        (HodgeAtoms.splitTorusOver (Spec (CommRingCat.of K))
          (ULift.{u} (Fin chart.X.rank))).X
      let V : Over (Spec (CommRingCat.of K)) := Over.mk (chart.V.ι ≫ W.hom)
      let X : Over (Spec (CommRingCat.of K)) := chart.X.X
      letI : ModObj Tp X := chart.X.action
      let etaOver : V ⟶ X := Over.homMk chart.eta chart.eta_over_base
      let inclV : V ⟶ W := Over.homMk chart.V.ι rfl
      ∃ (actV : ModObj G V),
        let actX : ModObj G X := Mod.scalarRestriction sub X
        letI : ModObj G V := actV
        letI : ModObj G X := actX
        IsModHom G inclV ∧
        ∃ (hEtaEquiv : IsModHom G etaOver),
        ∃ (QV QX : Over (Spec (CommRingCat.of K)))
          (hV_aff : IsAffine V.left) (hV_int : IsIntegral V.left)
          (hV_sep : IsSeparated V.hom)
          (hV_lft : LocallyOfFiniteType V.hom)
          (hV_qc : QuasiCompact V.hom)
          (hQV_aff : IsAffine QV.left) (hQV_int : IsIntegral QV.left)
          (hQV_sep : IsSeparated QV.hom)
          (hQV_lft : LocallyOfFiniteType QV.hom)
          (hQV_qc : QuasiCompact QV.hom)
          (hX_aff : IsAffine X.left)
          (hQX_aff : IsAffine QX.left) (hQX_int : IsIntegral QX.left)
          (hQX_sep : IsSeparated QX.hom)
          (hQX_lft : LocallyOfFiniteType QX.hom)
          (hQX_qc : QuasiCompact QX.hom),
          ∃ (qV : V ⟶ QV)
            (hqV : actV.smul ≫ qV = snd G V ≫ qV)
            (hgoodV : affineGoodQuotient G V QV actV qV hqV)
            (qX : X ⟶ QX)
            (hqX : actX.smul ≫ qX = snd G X ≫ qX)
            (hgoodX : affineGoodQuotient G X QX actX qX hqX),
            letI : IsAffine V.left := hV_aff
            letI : IsIntegral V.left := hV_int
            letI : IsSeparated V.hom := hV_sep
            letI : LocallyOfFiniteType V.hom := hV_lft
            letI : QuasiCompact V.hom := hV_qc
            letI : IsAffine QV.left := hQV_aff
            letI : IsIntegral QV.left := hQV_int
            letI : IsSeparated QV.hom := hQV_sep
            letI : LocallyOfFiniteType QV.hom := hQV_lft
            letI : QuasiCompact QV.hom := hQV_qc
            letI : IsAffine X.left := hX_aff
            letI : IsIntegral X.left := chart.X.integral
            letI : IsSeparated X.hom := chart.X.separated
            letI : LocallyOfFiniteType X.hom := chart.X.locallyOfFiniteType
            letI : QuasiCompact X.hom := chart.X.quasiCompact
            letI : IsAffine QX.left := hQX_aff
            letI : IsIntegral QX.left := hQX_int
            letI : IsSeparated QX.hom := hQX_sep
            letI : LocallyOfFiniteType QX.hom := hQX_lft
            letI : QuasiCompact QX.hom := hQX_qc
            HodgeAtoms.akmwStronglyEtaleEquivariantMorphism K V X QV QX
              actV qV hqV hgoodV actX qX hqX hgoodX etaOver chart.eta_etale
              hEtaEquiv

/-- A locally toric action in the sense of AKMW, expressed by saturated affine toric
charts on which the action is equivariantly strongly étale. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action"]
def locallyToricGmAction
    (K : Type u) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
    (W : Over (Spec (CommRingCat.of K)))
    [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    (actW : ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X W)
    (Q : Over (Spec (CommRingCat.of K)))
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : W ⟶ Q)
    (hpi : actW.smul ≫ pi =
      snd (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X W ≫ pi)
    (_hpi_good : affineGoodQuotient
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X W Q actW pi hpi) : Prop :=
  let G : Over (Spec (CommRingCat.of K)) :=
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X
  ∀ (p : W.left), IsClosed ({p} : Set W.left) →
    ∃ (chart : HodgeAtoms.ToricChartAtPoint W p),
      locallyToricGmActionOnChart K W actW Q pi p chart

end HodgeAtoms

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action
import HodgeAtoms.Nodes.Concepts.AkmwStronglyEtaleEquivariantMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

set_option hygiene false in
local notation "𝔾" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

set_option hygiene false in
local notation "𝐒" => Spec (CommRingCat.of K)

private theorem quasiCompact_of_isAffine_left {R : Type u} [CommRing R]
    (V : Over (Spec (CommRingCat.of R))) [IsAffine V.left] : QuasiCompact V.hom :=
  inferInstance

private theorem isIso_lift_left {S : Scheme.{u}} {V X QV QX : Over S} {eta : V ⟶ X} {qV : V ⟶ QV}
    {qX : X ⟶ QX} {g : QV ⟶ QX} (h : IsPullback eta.left qV.left qX.left g.left)
    (w : eta ≫ qX = qV ≫ g) : IsIso (pullback.lift eta qV w).left := by
  have h1 : IsPullback eta qV qX g :=
    IsPullback.of_map (Over.forget S) w h
  have h2 : pullback.lift eta qV w = h1.isoPullback.hom :=
    pullback.hom_ext (by rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst])
      (by rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd])
  rw [h2]
  infer_instance

/-- Let `π : W → Q` be a good quotient and `O` an affine open of `Q` with an equivariant étale
morphism from `π⁻¹(O)` to an affine toric variety `Y`, on which `𝔾ₘ` acts through a subgroup of the
torus, which is the base change of an étale morphism from `O` to a good quotient of `Y`. Then the
toric chart given by this morphism satisfies the conditions of a locally toric action. -/
theorem locallyToricGmActionOnChart_of_isPullback
    (K : Type u) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
    (W : Over 𝐒) [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] (actW : ModObj 𝔾 W)
    (Q : Over 𝐒) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (pi : W ⟶ Q)
    (hpi : actW.smul ≫ pi = snd 𝔾 W ≫ pi)
    (hgood : affineGoodQuotient 𝔾 W Q actW pi hpi) (p : W.left)
    (O : Q.left.Opens) (hO : IsAffineOpen O) (hpO : p ∈ pi.left ⁻¹ᵁ O)
    (Y : ToricVarietyOver 𝐒) (hYaff : IsAffine Y.X.left)
    (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{u} (Fin Y.rank))).X) (hsub : IsMonHom sub)
    (hmono : Mono sub) (QY : Over 𝐒) (hQ₁ : IsAffine QY.left) (hQ₂ : IsIntegral QY.left)
    (hQ₃ : IsSeparated QY.hom) (hQ₄ : LocallyOfFiniteType QY.hom) (hQ₅ : QuasiCompact QY.hom)
    (actY : ModObj 𝔾 Y.X)
    (hactY : actY = (let := Y.action; Mod.scalarRestriction sub Y.X))
    (qY : Y.X ⟶ QY) (hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY)
    (hgoodY : affineGoodQuotient 𝔾 Y.X QY actY qY hqY)
    (eta : (pi.left ⁻¹ᵁ O).toScheme ⟶ Y.X.left)
    (heta : eta ≫ Y.X.hom = (pi.left ⁻¹ᵁ O).ι ≫ W.hom)
    (g : O.toScheme ⟶ QY.left) (hgS : g ≫ QY.hom = O.ι ≫ Q.hom)
    (het : Etale eta) (hget : Etale g) (hpull : IsPullback eta (pi.left ∣_ O) qY.left g)
    (hequiv : ∀ _ : ModObj 𝔾 (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)),
      IsModHom 𝔾 (Over.homMk (pi.left ⁻¹ᵁ O).ι rfl :
        Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom) ⟶ W) →
      IsModHom 𝔾 (Over.homMk eta heta : Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom) ⟶ Y.X)) :
    locallyToricGmActionOnChart K W actW Q pi p
      { V := pi.left ⁻¹ᵁ O
        p_mem_V := hpO
        X := Y
        eta := eta
        eta_over_base := heta
        eta_etale := het } := by
  subst hactY
  obtain ⟨actV, iV, iQ, qV, hqV, hiV, hiQ, hmod, hcompat, hqVleft, -⟩ :=
    modObjRestrict_openPreimage 𝔾 W Q actW pi hpi O
  have hgoodV := affineGoodQuotient_restrict_preimage 𝔾 W Q actW pi hpi hgood O hO actV iV hiV iQ
    hiQ qV hqV hmod hcompat hqVleft
  have hiV' : iV = Over.homMk (pi.left ⁻¹ᵁ O).ι rfl := Over.OverMorphism.ext hiV
  rw [hiV'] at hmod
  have : IsAffineHom pi.left := hgood.1
  have hne : Nonempty O.toScheme := ⟨⟨_, hpO⟩⟩
  have hne' : Nonempty (pi.left ⁻¹ᵁ O).toScheme := ⟨⟨p, hpO⟩⟩
  let g' : Over.mk (O.ι ≫ Q.hom) ⟶ QY := Over.homMk g hgS
  have hcomm : qV ≫ g' = (Over.homMk eta heta : Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom) ⟶ Y.X) ≫ qY := by
    apply Over.OverMorphism.ext
    change qV.left ≫ g = eta ≫ qY.left
    rw [hqVleft]
    exact hpull.w.symm
  have a₁ : IsAffine (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)).left := hO.preimage pi.left
  have a₂ : IsIntegral (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)).left :=
    inferInstanceAs (IsIntegral (pi.left ⁻¹ᵁ O).toScheme)
  have a₃ : IsSeparated (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)).hom :=
    inferInstanceAs (IsSeparated ((pi.left ⁻¹ᵁ O).ι ≫ W.hom))
  have a₄ : LocallyOfFiniteType (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((pi.left ⁻¹ᵁ O).ι ≫ W.hom))
  have a₅ : QuasiCompact (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)).hom :=
    quasiCompact_of_isAffine_left _
  have b₁ : IsAffine (Over.mk (O.ι ≫ Q.hom)).left := hO
  have b₂ : IsIntegral (Over.mk (O.ι ≫ Q.hom)).left := inferInstanceAs (IsIntegral O.toScheme)
  have b₃ : IsSeparated (Over.mk (O.ι ≫ Q.hom)).hom := inferInstanceAs (IsSeparated (O.ι ≫ Q.hom))
  have b₄ : LocallyOfFiniteType (Over.mk (O.ι ≫ Q.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (O.ι ≫ Q.hom))
  have b₅ : QuasiCompact (Over.mk (O.ι ≫ Q.hom)).hom := quasiCompact_of_isAffine_left _
  have hYint := Y.integral
  have hYsep := Y.separated
  have hYlft := Y.locallyOfFiniteType
  have hYqc := Y.quasiCompact
  refine ⟨a₁, hYaff, Set.preimage_image_preimage, sub, hsub, hmono, actV, hmod,
    hequiv actV hmod, Over.mk (O.ι ≫ Q.hom), QY, a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅, hYaff,
    hQ₁, hQ₂, hQ₃, hQ₄, hQ₅, qV, hqV, hgoodV, qY, hqY, hgoodY, ?_⟩
  refine akmwStronglyEtaleEquivariantMorphism_of K _ Y.X _ QY actV qV hqV hgoodV _ qY hqY hgoodY
    _ het (hequiv actV hmod) g' hcomm hget ?_
  refine isIso_lift_left ?_ hcomm.symm
  rw [hqVleft]
  exact hpull

/-- An action with a good quotient `π : W → Q` is locally toric if every closed point of `W` lies
over an affine open `O` of `Q` with an equivariant étale morphism from `π⁻¹(O)` to an affine toric
variety `Y`, on which `𝔾ₘ` acts through a subgroup of the torus, such that the morphism is the
base change of an étale morphism from `O` to a good quotient of `Y`. -/
theorem locallyToricGmAction_of_charts
    (K : Type u) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
    (W : Over 𝐒) [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] (actW : ModObj 𝔾 W)
    (Q : Over 𝐒) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (pi : W ⟶ Q)
    (hpi : actW.smul ≫ pi = snd 𝔾 W ≫ pi)
    (hgood : affineGoodQuotient 𝔾 W Q actW pi hpi)
    (H : ∀ p : W.left, IsClosed ({p} : Set W.left) →
      ∃ (O : Q.left.Opens) (_ : IsAffineOpen O) (_ : pi.left p ∈ O)
        (Y : ToricVarietyOver 𝐒) (_ : IsAffine Y.X.left)
        (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{u} (Fin Y.rank))).X) (_ : IsMonHom sub)
        (_ : Mono sub) (QY : Over 𝐒) (_ : IsAffine QY.left) (_ : IsIntegral QY.left)
        (_ : IsSeparated QY.hom) (_ : LocallyOfFiniteType QY.hom) (_ : QuasiCompact QY.hom)
        (actY : ModObj 𝔾 Y.X)
        (_ : actY = (let := Y.action; Mod.scalarRestriction sub Y.X))
        (qY : Y.X ⟶ QY) (hqY : actY.smul ≫ qY = snd 𝔾 Y.X ≫ qY)
        (_ : affineGoodQuotient 𝔾 Y.X QY actY qY hqY)
        (eta : (pi.left ⁻¹ᵁ O).toScheme ⟶ Y.X.left)
        (heta : eta ≫ Y.X.hom = (pi.left ⁻¹ᵁ O).ι ≫ W.hom)
        (g : O.toScheme ⟶ QY.left) (_ : g ≫ QY.hom = O.ι ≫ Q.hom),
        Etale eta ∧ Etale g ∧ IsPullback eta (pi.left ∣_ O) qY.left g ∧
        ∀ _ : ModObj 𝔾 (Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom)),
          IsModHom 𝔾 (Over.homMk (pi.left ⁻¹ᵁ O).ι rfl :
            Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom) ⟶ W) →
          IsModHom 𝔾 (Over.homMk eta heta : Over.mk ((pi.left ⁻¹ᵁ O).ι ≫ W.hom) ⟶ Y.X)) :
    locallyToricGmAction K W actW Q pi hpi hgood := by
  intro p hp
  obtain ⟨O, hO, hpO, Y, hYaff, sub, hsub, hmono, QY, hQ₁, hQ₂, hQ₃, hQ₄, hQ₅, actY, hactY, qY,
    hqY, hgoodY, eta, heta, g, hgS, het, hget, hpull, hequiv⟩ := H p hp
  exact ⟨_, locallyToricGmActionOnChart_of_isPullback K W actW Q pi hpi hgood p O hO hpO Y hYaff sub
    hsub hmono QY hQ₁ hQ₂ hQ₃ hQ₄ hQ₅ actY hactY qY hqY hgoodY eta heta g hgS het hget hpull hequiv⟩

end HodgeAtoms

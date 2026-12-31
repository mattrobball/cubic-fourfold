module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.split_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_reynolds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.etale_saturated

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

set_option hygiene false in
local notation "𝔾" => (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X

set_option hygiene false in
local notation "𝐒" => Spec (CommRingCat.of K)

/-- Étaleness of the quotient map in Luna's fundamental lemma for `𝔾ₘ` (Abramovich–Temkin,
Lemma 5.6.2(ii)). Under the hypotheses of the fundamental lemma at the `K`-point `p`, a morphism
`g : QV → QX` of the quotients with `qV ≫ g = η ≫ qX` is étale on some principal open `D(a)` of
`QV` containing `qV(p)`, hence on every principal open `D(a') ⊆ D(a)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale"]
theorem lunaQuotientEtale
    (K : Type u) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
    (V X QV QX : Over 𝐒)
    [IsAffine V.left] [IsIntegral V.left] [IsSeparated V.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    [IsAffine QV.left] [IsIntegral QV.left] [IsSeparated QV.hom]
    [LocallyOfFiniteType QV.hom] [QuasiCompact QV.hom]
    [IsAffine X.left] [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAffine QX.left] [IsIntegral QX.left] [IsSeparated QX.hom]
    [LocallyOfFiniteType QX.hom] [QuasiCompact QX.hom]
    (actV : ModObj 𝔾 V) (qV : V ⟶ QV) (hqV : actV.smul ≫ qV = snd 𝔾 V ≫ qV)
    (hgoodV : affineGoodQuotient 𝔾 V QV actV qV hqV)
    (actX : ModObj 𝔾 X) (qX : X ⟶ QX) (hqX : actX.smul ≫ qX = snd 𝔾 X ≫ qX)
    (hgoodX : affineGoodQuotient 𝔾 X QX actX qX hqX)
    (eta : V ⟶ X) (hEtaEquivariant : IsModHom 𝔾 eta)
    (p : 𝟙_ (Over 𝐒) ⟶ V)
    (hEtaleAt : ∃ O : V.left.Opens, Set.range p.left.base ⊆ (O : Set V.left) ∧
      Etale (O.ι ≫ eta.left))
    (hOrbitClosedV : IsClosed (Set.range (TauCeti.orbitMap 𝔾 p).left.base))
    (hOrbitClosedX : IsClosed (Set.range (TauCeti.orbitMap 𝔾 (p ≫ eta)).left.base))
    (hOrbitIso : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾,
      p ≫ (TauCeti.translation V t).hom ≫ eta = p ≫ eta →
        p ≫ (TauCeti.translation V t).hom = p)
    (g : QV ⟶ QX) (hg : qV ≫ g = eta ≫ qX) :
    ∃ a : Γ(QV.left, ⊤),
      Set.range (p ≫ qV).left.base ⊆ (QV.left.basicOpen a : Set QV.left) ∧
      ∀ a' : Γ(QV.left, ⊤), QV.left.basicOpen a' ≤ QV.left.basicOpen a →
        Etale ((QV.left.basicOpen a').ι ≫ g.left) := by
  obtain ⟨a₁, hp₁, hcart⟩ := lunaCartesianNeighborhood K V X QV QX actV qV hqV hgoodV actX qX
    hqX hgoodX eta hEtaEquivariant p hEtaleAt hOrbitClosedV hOrbitClosedX hOrbitIso g hg
  obtain ⟨a₂, hp₂, het⟩ := exists_basicOpen_etale_of_closed_orbit K V X QV actV actX qV hqV
    hgoodV eta hEtaEquivariant p hEtaleAt hOrbitClosedV
  refine ⟨a₁ * a₂, ?_, fun a' ha' => ?_⟩
  · rw [Scheme.basicOpen_mul]
    exact Set.subset_inter hp₁ hp₂
  rw [Scheme.basicOpen_mul] at ha'
  let U : QV.left.Opens := QV.left.basicOpen a'
  have hU : IsAffine U := (isAffineOpen_top QV.left).basicOpen a'
  -- `g` restricted to `U` is of finite presentation
  have : IsLocallyNoetherian QX.left := LocallyOfFiniteType.isLocallyNoetherian QX.hom
  have : LocallyOfFiniteType g.left := by
    have : LocallyOfFiniteType (g.left ≫ QX.hom) := by
      rw [Over.w g]
      infer_instance
    exact locallyOfFiniteType_of_comp g.left QX.hom
  -- the weight zero retraction of the functions on `X`
  let _ : ModObj 𝔾 X := actX
  obtain ⟨r, hr1, hr, -⟩ := exists_reynolds_of_affineGoodQuotient K
    TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
    (exists_injective_character_multiplicativeCharacterGroup K) X QX qX
    (congrArg CommaMorphism.left hqX) hgoodX
  -- the base change of `g` along `qX` is the equivariant morphism
  let P := Limits.pullback qX g
  let p₁ : P.left ⟶ X.left := (pullback.fst qX g).left
  let p₂ : P.left ⟶ QV.left := (pullback.snd qX g).left
  let c : V.left ⟶ P.left := (pullback.lift eta qV hg.symm).left
  let W : P.left.Opens := p₂ ⁻¹ᵁ U
  have hP : IsPullback p₁ p₂ qX.left g.left :=
    (IsPullback.of_hasPullback qX g).map (Over.forget _)
  have hW : IsPullback (W.ι ≫ p₁) (p₂ ∣_ U) qX.left (U.ι ≫ g.left) :=
    IsPullback.paste_horiz (isPullback_morphismRestrict p₂ U).flip hP
  have hc₁ : c ≫ p₁ = eta.left := congrArg CommaMorphism.left (pullback.lift_fst eta qV hg.symm)
  have hc₂ : c ≫ p₂ = qV.left := congrArg CommaMorphism.left (pullback.lift_snd eta qV hg.symm)
  have hiso : IsIso (c ∣_ W) := hcart a' (ha'.trans inf_le_left)
  have hle : c ⁻¹ᵁ W ≤ qV.left ⁻¹ᵁ QV.left.basicOpen a₂ := by
    have h : c ⁻¹ᵁ W = qV.left ⁻¹ᵁ U := by
      rw [← hc₂]
      rfl
    rw [h]
    exact Scheme.Hom.preimage_mono _ (ha'.trans inf_le_right)
  have hW₁ : Etale (W.ι ≫ p₁) := by
    have h₁ : Etale ((c ⁻¹ᵁ W).ι ≫ eta.left) := by
      rw [← Scheme.homOfLE_ι V.left hle, Category.assoc]
      infer_instance
    have h₂ : W.ι ≫ p₁ = inv (c ∣_ W) ≫ (c ⁻¹ᵁ W).ι ≫ eta.left := by
      rw [IsIso.eq_inv_comp, morphismRestrict_ι_assoc, hc₁]
    rw [h₂]
    infer_instance
  have : Etale (pullback.fst qX.left (U.ι ≫ g.left)) := by
    rw [← hW.isoPullback_inv_fst]
    infer_instance
  exact etale_of_etale_pullback_fst_of_split qX.left (U.ι ≫ g.left) r hr1 hr

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.etale_saturated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.cartesian_over_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.etale_case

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

/-- Cartesian part of Luna's fundamental lemma for `𝔾ₘ` (Abramovich–Temkin, Lemma 5.6.2(i) with
§5.3.1). Under the hypotheses of the fundamental lemma at the `K`-point `p`, for a morphism
`g : QV → QX` of the quotients with `qV ≫ g = η ≫ qX`, there is a principal open `D(a)` of `QV`
containing `qV(p)` such that over every principal open `D(a') ⊆ D(a)` the canonical map
`V → X ×_{QX} QV` restricts to an isomorphism of the inverse images of `D(a')`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood"]
theorem lunaCartesianNeighborhood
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
        IsIso ((pullback.lift eta qV hg.symm).left ∣_
          ((pullback.snd qX g).left ⁻¹ᵁ QV.left.basicOpen a')) := by
  obtain ⟨h, hph, het⟩ := exists_basicOpen_etale_of_closed_orbit K V X QV actV actX qV hqV hgoodV
    eta hEtaEquivariant p hEtaleAt hOrbitClosedV
  obtain ⟨actV', iV, iQ, qV', hqV', hiV, hiQ, hmodV, hcompat, hqV'left, -⟩ :=
    modObjRestrict_openPreimage 𝔾 V QV actV qV hqV (QV.left.basicOpen h)
  have hO : IsAffineOpen (QV.left.basicOpen h) := (isAffineOpen_top QV.left).basicOpen h
  have hgoodV' := affineGoodQuotient_restrict_preimage 𝔾 V QV actV qV hqV hgoodV
    (QV.left.basicOpen h) hO actV' iV hiV iQ hiQ qV' hqV' hmodV hcompat hqV'left
  have : IsAffineHom qV.left := hgoodV.1
  have a₁ : IsAffine (Over.mk ((qV.left ⁻¹ᵁ QV.left.basicOpen h).ι ≫ V.hom)).left :=
    hO.preimage qV.left
  have a₂ : IsAffine (Over.mk ((QV.left.basicOpen h).ι ≫ QV.hom)).left := hO
  have f₁ : LocallyOfFiniteType (Over.mk ((qV.left ⁻¹ᵁ QV.left.basicOpen h).ι ≫ V.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((qV.left ⁻¹ᵁ QV.left.basicOpen h).ι ≫ V.hom))
  have f₂ : LocallyOfFiniteType (Over.mk ((QV.left.basicOpen h).ι ≫ QV.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType ((QV.left.basicOpen h).ι ≫ QV.hom))
  have oV : IsOpenImmersion iV.left := by
    rw [hiV]
    infer_instance
  have mV : Mono iV := Over.mono_of_mono_left iV
  -- the point `p` of the restricted scheme
  have hpr : Set.range p.left ⊆ Set.range iV.left := by
    rw [hiV]
    change _ ⊆ Set.range (qV.left ⁻¹ᵁ QV.left.basicOpen h).ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact hph ⟨t, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : 𝟙_ (Over 𝐒) ⟶ Over.mk ((qV.left ⁻¹ᵁ QV.left.basicOpen h).ι ≫ V.hom),
      p' ≫ iV = p :=
    ⟨Over.homMk (IsOpenImmersion.lift iV.left p.left hpr) (by
      rw [← Over.w iV, IsOpenImmersion.lift_fac_assoc, Over.w p]), by
      apply Over.OverMorphism.ext
      exact IsOpenImmersion.lift_fac _ _ _⟩
  have hmod : IsModHom 𝔾 (iV ≫ eta) := inferInstance
  have het' : Etale (iV ≫ eta).left := by
    rw [Over.comp_left, hiV]
    exact het
  obtain ⟨r, hpr', hcart⟩ := exists_isPullback_basicOpen_of_etale K
    (Over.mk ((qV.left ⁻¹ᵁ QV.left.basicOpen h).ι ≫ V.hom)) X
    (Over.mk ((QV.left.basicOpen h).ι ≫ QV.hom)) QX qV' (congrArg CommaMorphism.left hqV') hgoodV'
    qX (congrArg CommaMorphism.left hqX) hgoodX (iV ≫ eta) p'
    (by rwa [← Category.assoc, hp'])
    (by
      intro t ht
      have h1 : (TauCeti.translation _ t).hom ≫ iV = iV ≫ (TauCeti.translation V t).hom :=
        TauCeti.translation_hom_comp t iV
      rw [← cancel_mono iV, Category.assoc, h1, ← Category.assoc, hp']
      apply hOrbitIso
      rw [← Category.assoc ((TauCeti.translation _ t).hom), h1, Category.assoc,
        ← Category.assoc, ← Category.assoc, hp', Category.assoc] at ht
      refine ht.trans ?_
      rw [← Category.assoc, hp'])
    (iQ ≫ g) (by rw [← Category.assoc, hcompat, Category.assoc, hg, Category.assoc])
  -- a principal open of `QV` inside the image of `D(r)`
  let T : Over 𝐒 := 𝟙_ (Over 𝐒)
  let pt : T.left := IsLocalRing.closedPoint K
  let U : QV.left.Opens := (QV.left.basicOpen h).ι ''ᵁ
    (Over.mk ((QV.left.basicOpen h).ι ≫ QV.hom)).left.basicOpen r
  have hpt : (p ≫ qV).left pt ∈ U := by
    have h1 : p ≫ qV = (p' ≫ qV') ≫ iQ := by
      rw [Category.assoc, hcompat, ← Category.assoc, hp']
    rw [h1]
    refine ⟨(p' ≫ qV').left pt, hpr' ⟨pt, rfl⟩, ?_⟩
    rw [Over.comp_left (p' ≫ qV') iQ, hiQ]
    rfl
  obtain ⟨a, haU, hpa⟩ := (isAffineOpen_top QV.left).exists_basicOpen_le
    (V := U) ⟨(p ≫ qV).left pt, hpt⟩ trivial
  refine ⟨a, ?_, fun a' ha' => ?_⟩
  · rintro _ ⟨y, rfl⟩
    have hy : y = pt := Subsingleton.elim (α := PrimeSpectrum K) y pt
    rw [hy]
    exact hpa
  -- the square is cartesian over `D(a)`
  have hUh : U ≤ QV.left.basicOpen h := (QV.left.basicOpen h).ι_image_le _
  have hah : QV.left.basicOpen a ≤ QV.left.basicOpen h := haU.trans hUh
  have hsq : IsPullback (qV.left ⁻¹ᵁ QV.left.basicOpen h).ι (qV.left ∣_ QV.left.basicOpen h) qV.left
      (QV.left.basicOpen h).ι := (isPullback_morphismRestrict _ _).flip
  have hsqa : IsPullback (qV.left ⁻¹ᵁ QV.left.basicOpen a).ι (qV.left ∣_ QV.left.basicOpen a) qV.left
      (QV.left.basicOpen a).ι := (isPullback_morphismRestrict _ _).flip
  have hsqa' : IsPullback
      (V.left.homOfLE (show qV.left ⁻¹ᵁ QV.left.basicOpen a ≤ qV.left ⁻¹ᵁ QV.left.basicOpen h from
        fun _ hv => hah hv))
      (qV.left ∣_ QV.left.basicOpen a) (qV.left ∣_ QV.left.basicOpen h) (QV.left.homOfLE hah) := by
    refine IsPullback.of_right (h₁₂ := (qV.left ⁻¹ᵁ QV.left.basicOpen h).ι)
      (h₂₂ := (QV.left.basicOpen h).ι) (v₁₃ := qV.left) ?_ ?_ hsq
    · rwa [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    · rw [← cancel_mono (QV.left.basicOpen h).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  rw [← hqV'left] at hsqa'
  have hcart' := isPullback_comp_of_range_subset hcart hsqa' (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz', hzz⟩ := haU z.2
    have h1 : QV.left.homOfLE hah z = z' := by
      apply (QV.left.basicOpen h).ι.isOpenEmbedding.injective
      refine Eq.trans ?_ hzz.symm
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      rfl
    rw [h1]
    exact hz')
  have hcart'' : IsPullback ((qV.left ⁻¹ᵁ QV.left.basicOpen a).ι ≫ eta.left)
      (qV.left ∣_ QV.left.basicOpen a) qX.left ((QV.left.basicOpen a).ι ≫ g.left) := by
    rw [Over.comp_left, Over.comp_left, hiV, hiQ] at hcart'
    simpa only [Scheme.homOfLE_ι_assoc] using hcart'
  have hP : IsPullback (pullback.fst qX g).left (pullback.snd qX g).left qX.left g.left :=
    (IsPullback.of_hasPullback qX g).map (Over.forget 𝐒)
  refine isIso_restrict_of_isPullback hcart'' hP _ ?_ ?_ _ ha'
  · rw [← Over.comp_left, pullback.lift_fst]
  · rw [← Over.comp_left, pullback.lift_snd]

end HodgeAtoms

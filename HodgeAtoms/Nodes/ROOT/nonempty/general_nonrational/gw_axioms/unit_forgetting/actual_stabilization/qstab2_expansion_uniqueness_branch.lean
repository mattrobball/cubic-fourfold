module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.AlgebraicGeometry.Stalk

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  IsLocalRing

namespace HodgeAtoms

universe u

/-- A ring map from a local ring to the fraction field of a valuation ring `B`, which restricts
to the inclusion of `B` along a local homomorphism `B → A`, takes its values in `B`. -/
private theorem exists_retraction_of_valuationRing {B A K : Type*} [CommRing B] [IsDomain B]
    [ValuationRing B] [CommRing A] [IsLocalRing A] [Field K] [Algebra B K] [IsFractionRing B K]
    (f : B →+* A) [IsLocalHom f] (θ : A →+* K) (h : θ.comp f = algebraMap B K) :
    ∃ ψ : A →+* B, (algebraMap B K).comp ψ = θ ∧ IsLocalHom ψ := by
  have hf : ∀ b, θ (f b) = algebraMap B K b := fun b => RingHom.congr_fun h b
  have hrange : ∀ x : A, θ x ∈ (algebraMap B K).range := by
    intro x
    rcases ValuationRing.isInteger_or_isInteger B (θ x) with h1 | ⟨w, hw⟩
    · exact h1
    by_cases hx : θ x = 0
    · exact ⟨0, by rw [map_zero, hx]⟩
    have hwx : algebraMap B K w * θ x = 1 := by rw [hw, inv_mul_cancel₀ hx]
    by_cases hwu : IsUnit w
    · obtain ⟨v, hv⟩ := hwu.exists_right_inv
      refine ⟨v, ?_⟩
      have h1 : algebraMap B K w * algebraMap B K v = 1 := by rw [← map_mul, hv, map_one]
      have h2 : algebraMap B K w ≠ 0 := left_ne_zero_of_mul_eq_one h1
      exact mul_left_cancel₀ h2 (h1.trans hwx.symm)
    have hfw : f w ∈ maximalIdeal A := by
      rw [mem_maximalIdeal]
      exact fun hu => hwu (isUnit_of_map_unit f w hu)
    have hu : IsUnit (1 - f w * x) :=
      isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal A).mul_mem_right x hfw)
    have h0 : θ (1 - f w * x) = 0 := by
      rw [map_sub, map_one, map_mul, hf, hwx, sub_self]
    exact absurd h0 (hu.map θ).ne_zero
  let e : B ≃+* (algebraMap B K).range :=
    RingEquiv.ofBijective (algebraMap B K).rangeRestrict
      ⟨fun a b hab => IsFractionRing.injective B K (congrArg Subtype.val hab),
        (algebraMap B K).rangeRestrict_surjective⟩
  let ψ : A →+* B := e.symm.toRingHom.comp (θ.codRestrict (algebraMap B K).range hrange)
  have hψ : ∀ x, algebraMap B K (ψ x) = θ x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply (θ.codRestrict (algebraMap B K).range hrange x))
  refine ⟨ψ, RingHom.ext hψ, ⟨fun x hx => ?_⟩⟩
  by_contra hxu
  have hxm : x ∈ maximalIdeal A := (mem_maximalIdeal x).mpr hxu
  have hfu : IsUnit (f (ψ x)) := hx.map f
  have hu : IsUnit (x - f (ψ x)) := by
    by_contra hn
    have h1 : x - (x - f (ψ x)) ∈ maximalIdeal A :=
      (maximalIdeal A).sub_mem hxm ((mem_maximalIdeal _).mpr hn)
    rw [sub_sub_cancel] at h1
    exact (mem_maximalIdeal _).mp h1 hfu
  have h0 : θ (x - f (ψ x)) = 0 := by rw [map_sub, hf, hψ, sub_self]
  exact (hu.map θ).ne_zero h0

/-- A generic lift over a valuation local ring of the target extends through every point of the
source over the closed point to which the generic lift specializes. -/
private theorem exists_lift_of_specializes {X Y : Scheme.{u}} (r : X ⟶ Y) (y : Y) (a : X)
    (ha : r a = y) [IsDomain (Y.presheaf.stalk y)] [ValuationRing (Y.presheaf.stalk y)]
    {K : Type u} [Field K] [Algebra (Y.presheaf.stalk y) K]
    [IsFractionRing (Y.presheaf.stalk y) K] (g : Spec (.of K) ⟶ X)
    (hg : g ≫ r = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) K)) ≫
      Y.fromSpecStalk y)
    (hspec : g (closedPoint K) ⤳ a) :
    ∃ l : Spec (Y.presheaf.stalk y) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) K)) ≫ l = g ∧
        l ≫ r = Y.fromSpecStalk y ∧ l (closedPoint (Y.presheaf.stalk y)) = a := by
  subst ha
  let θ : X.presheaf.stalk a ⟶ CommRingCat.of K :=
    X.presheaf.stalkSpecializes hspec ≫ Scheme.stalkClosedPointTo (R := CommRingCat.of K) g
  have hθg : Spec.map θ ≫ X.fromSpecStalk a = g := by
    dsimp only [θ]
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := CommRingCat.of K) g
  have hθ : r.stalkMap a ≫ θ =
      CommRingCat.ofHom (algebraMap (Y.presheaf.stalk (r a)) K) := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk (r a)), Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, reassoc_of% hθg]
    exact hg
  obtain ⟨ψ, hψθ, hψ⟩ := exists_retraction_of_valuationRing
    (B := Y.presheaf.stalk (r a)) (A := X.presheaf.stalk a) (K := K)
    (r.stalkMap a).hom θ.hom (congrArg CommRingCat.Hom.hom hθ)
  have h1 : CommRingCat.ofHom ψ ≫
      CommRingCat.ofHom (algebraMap (Y.presheaf.stalk (r a)) K) = θ :=
    CommRingCat.hom_ext hψθ
  have h2 : r.stalkMap a ≫ CommRingCat.ofHom ψ = 𝟙 _ := by
    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    refine IsFractionRing.injective (Y.presheaf.stalk (r a)) K ?_
    have e1 := RingHom.congr_fun hψθ ((r.stalkMap a).hom b)
    have e2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hθ) b
    exact e1.trans e2
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk a, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact (congrArg (· ≫ X.fromSpecStalk a)
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map h1))).trans hθg
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc]
    exact (congrArg (· ≫ Y.fromSpecStalk (r a)) ((Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map h2).trans (Spec.map_id _)))).trans (Category.id_comp _)
  · have : IsLocalHom (CommRingCat.ofHom ψ).hom := hψ
    have h3 : Spec.map (CommRingCat.ofHom ψ) (closedPoint (Y.presheaf.stalk (r a))) =
        closedPoint (X.presheaf.stalk a) :=
      IsLocalRing.comap_closedPoint ψ
    exact (congrArg (X.fromSpecStalk a) h3).trans Scheme.fromSpecStalk_closedPoint

/-- **Only one branch over a smooth point of a curve.** Let `r : X ⟶ Y` be separated, let `y`
be a closed point of `Y` whose local ring is a discrete valuation ring, and suppose that `r` is
an isomorphism over the complement of `y`. Then two points of the fibre over `y` which both have
a generization outside the fibre are equal. -/
theorem eq_of_specializes_of_isIso_morphismRestrict_compl {X Y : Scheme.{u}} (r : X ⟶ Y)
    [IsSeparated r] (y : Y) [IsDomain (Y.presheaf.stalk y)]
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] (U : Y.Opens) (hU : (U : Set Y) = {y}ᶜ)
    [IsIso (r ∣_ U)] {a b a' b' : X} (ha : r a = y) (hb : r b = y) (haa : a' ⤳ a)
    (hbb : b' ⤳ b) (ha' : r a' ≠ y) (hb' : r b' ≠ y) : a = b := by
  have hmemU : ∀ z : Y, z ∈ U ↔ z ≠ y := fun z => by
    rw [← SetLike.mem_coe, hU, Set.mem_compl_iff, Set.mem_singleton_iff]
  -- the only generization of `y` other than `y` is the generic point of its local ring
  have hgen : ∀ z : Y, z ⤳ y → z ≠ y →
      z = Y.fromSpecStalk y (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) := by
    intro z hz hzy
    have hmem : z ∈ Set.range (Y.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact hz
    obtain ⟨q, hq⟩ := hmem
    have hq0 : q = (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) := by
      refine PrimeSpectrum.ext ?_
      by_contra hne
      have hne' : q.asIdeal ≠ ⊥ := fun h => hne h
      have hmax : q.asIdeal.IsMaximal := IsPrime.to_maximal_ideal (hpi := q.isPrime) hne'
      have hcl : q = closedPoint (Y.presheaf.stalk y) :=
        PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
      exact hzy (by rw [← hq, hcl, Scheme.fromSpecStalk_closedPoint])
    rw [← hq, hq0]
  have hinj : ∀ x x' : X, r x ∈ U → r x = r x' → x = x' := by
    intro x x' hx hxx'
    have hx' : r x' ∈ U := hxx' ▸ hx
    have h : (r ∣_ U) ⟨x, hx⟩ = (r ∣_ U) ⟨x', hx'⟩ :=
      Subtype.ext ((morphismRestrict_base_coe r U ⟨x, hx⟩).trans
        (hxx'.trans (morphismRestrict_base_coe r U ⟨x', hx'⟩).symm))
    exact congrArg Subtype.val ((r ∣_ U).isOpenEmbedding.injective h)
  have hra : r a' = Y.fromSpecStalk y (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) :=
    hgen _ (ha ▸ haa.map r.continuous) ha'
  have hrb : r b' = Y.fromSpecStalk y (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) :=
    hgen _ (hb ▸ hbb.map r.continuous) hb'
  have hab' : a' = b' := hinj _ _ ((hmemU _).mpr ha') (hra.trans hrb.symm)
  subst hab'
  let K := FractionRing (Y.presheaf.stalk y)
  let m : Spec (.of K) ⟶ Spec (Y.presheaf.stalk y) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) K))
  have hmpt : m (closedPoint K) = (⊥ : PrimeSpectrum (Y.presheaf.stalk y)) := by
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (algebraMap (Y.presheaf.stalk y) K) (maximalIdeal K) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ K)
  have hjpt : (m ≫ Y.fromSpecStalk y) (closedPoint K) = r a' :=
    (congrArg (Y.fromSpecStalk y) hmpt).trans hra.symm
  have hrangeU : Set.range (m ≫ Y.fromSpecStalk y) ⊆ Set.range U.ι := by
    rintro _ ⟨s, rfl⟩
    have hs : s = closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [Scheme.Opens.range_ι, hs, hjpt]
    exact (hmemU _).mpr ha'
  let g : Spec (.of K) ⟶ X :=
    IsOpenImmersion.lift U.ι (m ≫ Y.fromSpecStalk y) hrangeU ≫ inv (r ∣_ U) ≫ (r ⁻¹ᵁ U).ι
  have hg : g ≫ r = m ≫ Y.fromSpecStalk y := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      IsOpenImmersion.lift_fac]
  have hgpt : g (closedPoint K) = a' := by
    have h1 : r (g (closedPoint K)) = r a' :=
      (congrArg (fun f : Spec (.of K) ⟶ Y => f (closedPoint K)) hg).trans hjpt
    exact hinj _ _ (h1 ▸ (hmemU _).mpr ha') h1
  obtain ⟨la, hla, hlar, hlapt⟩ :=
    exists_lift_of_specializes r y a ha (K := K) g hg (hgpt ▸ haa)
  obtain ⟨lb, hlb, hlbr, hlbpt⟩ :=
    exists_lift_of_specializes r y b hb (K := K) g hg (hgpt ▸ hbb)
  have hm : IsDominant m :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (algebraMap (Y.presheaf.stalk y) K)).2 (by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ K)]
        exact bot_le)⟩
  have hl : la = lb :=
    ext_of_isDominant_of_isSeparated r (hlar.trans hlbr.symm) m (hla.trans hlb.symm)
  rw [← hlapt, ← hlbpt, hl]

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Hironaka.Scheme.BlowUp.InverseImage
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable (K : Type u) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)

/-- The ring of Laurent polynomials. -/
private abbrev Laurent := MonoidAlgebra K (multiplicativeCharacterGroup.{u})

local notation "ℭ" => Laurent K
local notation "𝐂" => Scheme.asOver (Spec (CommRingCat.of ℭ)) 𝐒
local notation "𝐓" => Scheme.asOver (Spec (CommRingCat.of K)) 𝐒

/-- The coordinate of the multiplicative group. -/
private noncomputable def coordT : ℭ := MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1

/-- The universal point of the multiplicative group: an isomorphism whose value is the
coordinate. -/
private theorem exists_universal_point :
    ∃ t : 𝐂 ⟶ 𝔾, IsIso t.left ∧
      ((multiplicativeGroupSchemePointsMulEquiv (R := K) (A := ℭ) t : ℭˣ) : ℭ) = coordT K := by
  let M : TauCeti.FGCommGrpCat.{u} := multiplicativeCharacterGroup.{u}
  let t := (groupSchemePointsMulEquiv (R := K) (A := ℭ) M).symm (WithConv.toConv (AlgHom.id K ℭ))
  refine ⟨t, ?_, ?_⟩
  · have h : t.left = Spec.map (CommRingCat.ofHom (AlgHom.id K ℭ).toRingHom) ≫
        eqToHom (groupScheme_X_left K M).symm := groupSchemePointsMulEquiv_symm_apply_left M _
    rw [h]
    have : IsIso (CommRingCat.ofHom (AlgHom.id K ℭ).toRingHom) :=
      inferInstanceAs (IsIso (𝟙 (CommRingCat.of ℭ)))
    have h1 : IsIso (Spec.map (CommRingCat.ofHom (AlgHom.id K ℭ).toRingHom)) := inferInstance
    exact IsIso.comp_isIso' h1 inferInstance
  · rw [multiplicativeGroupSchemePointsMulEquiv_apply, schemePointsMulEquiv_apply_coe,
      MulEquiv.apply_symm_apply]
    rfl

/-- The Laurent polynomial ring is integral over any subring containing the constants and positive
powers of the coordinate and of its inverse. -/
private theorem isIntegral_of_powers {A : Type u} [CommRing A] (φ : A →+* ℭ)
    (hK : ∀ k : K, ∃ a, φ a = algebraMap K ℭ k) (T : ℭˣ) (hT : (T : ℭ) = coordT K) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h₁ : ∃ a, φ a = (T : ℭ) ^ m)
    (h₂ : ∃ a, φ a = ((T⁻¹ : ℭˣ) : ℭ) ^ n) : φ.IsIntegral := by
  let := φ.toAlgebra
  have hal : ∀ a, algebraMap A ℭ a = φ a := fun a => rfl
  have hT1 : IsIntegral A (T : ℭ) := by
    refine IsIntegral.of_pow hm ?_
    obtain ⟨a, ha⟩ := h₁
    exact ha ▸ (hal a ▸ isIntegral_algebraMap)
  have hT2 : IsIntegral A ((T⁻¹ : ℭˣ) : ℭ) := by
    refine IsIntegral.of_pow hn ?_
    obtain ⟨a, ha⟩ := h₂
    exact ha ▸ (hal a ▸ isIntegral_algebraMap)
  have hsingle : ∀ k : ℤ, MonoidAlgebra.single
      (ULift.up (Multiplicative.ofAdd k) : ULift.{u} (Multiplicative ℤ)) (1 : K) =
      ((T ^ k : ℭˣ) : ℭ) := by
    intro k
    let of : ULift.{u} (Multiplicative ℤ) →* ℭˣ := (MonoidAlgebra.of K _).toHomUnits
    have h1 : of (ULift.up (Multiplicative.ofAdd 1)) = T := by
      ext1
      rw [hT]
      rfl
    have h2 : of (ULift.up (Multiplicative.ofAdd k)) = T ^ k := by
      rw [← h1, ← map_zpow]
      congr 1
      change ULift.up (Multiplicative.ofAdd k) = ULift.up (Multiplicative.ofAdd (1 : ℤ) ^ k)
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [← h2]
    rfl
  intro z
  change IsIntegral A z
  induction z using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨k⟩ := m
    change IsIntegral A (MonoidAlgebra.single (ULift.up k) (1 : K))
    rw [show k = Multiplicative.ofAdd k.toAdd from rfl, hsingle]
    obtain ⟨n, hn | hn⟩ := k.toAdd.eq_nat_or_neg
    · rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]
      exact hT1.pow n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact hT2.pow n
  | add a b ha hb => exact ha.add hb
  | smul r a ha =>
    obtain ⟨s, hs⟩ := hK r
    rw [Algebra.smul_def, ← hs]
    exact (hal s ▸ isIntegral_algebraMap).mul ha

/-- If a function of positive weight `m` and a function of weight `-m` do not vanish at the
rational point `q` of an affine scheme with an action of `𝔾ₘ`, then the orbit of `q` is closed: the
orbit map is integral. -/
theorem isClosed_orbit_of_weight_pair (V : Over 𝐒) [IsAffine V.left] [ModObj 𝔾 V]
    (q : 𝟙_ (Over 𝐒) ⟶ V) {m : ℕ} (hm : 0 < m) {a b : Γ(V.left, ⊤)}
    (ha : IsWeightFunction K V m a) (hb : IsWeightFunction K V (-m) b)
    (hqa : q.left.appTop a ≠ 0) (hqb : q.left.appTop b ≠ 0) :
    IsClosed (Set.range (TauCeti.orbitMap 𝔾 q).left.base) := by
  let := V.hom.hironaka_sectionsAlgebra ⊤
  have halg := specMap_sectionsAlgebra_top K V
  obtain ⟨t, htiso, ht⟩ := exists_universal_point K
  obtain ⟨T, hT⟩ : ∃ T, T = multiplicativeGroupSchemePointsMulEquiv (R := K) (A := ℭ) t := ⟨_, rfl⟩
  rw [← hT] at ht
  obtain ⟨q₀, hq₀, hne, -⟩ := exists_value_unitPoint K V halg q
  let v : 𝐂 ⟶ V := toUnit 𝐂 ≫ q
  have hv := hq₀ ℭ
  let o : 𝐂 ⟶ V := t ≫ TauCeti.orbitMap 𝔾 q
  have ho : o = t • v := TauCeti.comp_orbitMap 𝔾 t q
  have hrange : Set.range (TauCeti.orbitMap 𝔾 q).left.base = Set.range o.left.base := by
    have h1 : Function.Surjective t.left.base := t.left.surjective
    change _ = Set.range ((TauCeti.orbitMap 𝔾 q).left.base ∘ t.left.base)
    rw [h1.range_comp]
  obtain ⟨φ, hφ⟩ := exists_algHom_of_point V halg o
  have hscale : ∀ (d : ℤ) (a : Γ(V.left, ⊤)), IsWeightFunction K V d a → q.left.appTop a ≠ 0 →
      φ (a * algebraMap K _ (q₀ a)⁻¹) = ((T ^ d : ℭˣ) : ℭ) := by
    intro d a ha hqa
    have h1 : φ a = ((T ^ d : ℭˣ) : ℭ) * algebraMap K ℭ (q₀ a) := by
      apply AlgebraicGeometry.Scheme.IdealSheafData.injective_ΓSpecIso_inv (S := CommRingCat.of ℭ)
      rw [← hφ, ho, hT]
      exact isWeightFunction_iff.mp ha ℭ t v _ (hv a)
    rw [map_mul, AlgHom.commutes, h1, mul_assoc, ← map_mul,
      mul_inv_cancel₀ (fun h => hqa ((hne a).mpr h)), map_one, mul_one]
  have hint : φ.toRingHom.IsIntegral := by
    refine isIntegral_of_powers K φ.toRingHom (fun k => ⟨algebraMap K _ k, φ.commutes k⟩) T ht
      hm hm ⟨_, (hscale m a ha hqa).trans ?_⟩ ⟨_, (hscale (-m) b hb hqb).trans ?_⟩
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have hoint : IsIntegralHom o.left := by
    have h1 : o.left = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ V.left.isoSpec.inv := by
      have h0 : V.left.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(V.left, ⊤)).hom :=
        Scheme.toSpecΓ_appTop V.left
      have h2 : V.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(V.left, ⊤)).inv := by
        rw [← cancel_mono (Scheme.ΓSpecIso Γ(V.left, ⊤)).hom, Iso.inv_hom_id, ← h0,
          ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
        exact Scheme.Hom.id_appTop
      refine ext_of_isAffine ?_
      ext c
      rw [Scheme.Hom.comp_appTop, h2]
      exact (hφ c).trans (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) c)
    have h2 : IsIntegralHom (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      IsIntegralHom.SpecMap_iff.mpr hint
    rw [h1]
    exact MorphismProperty.comp_mem @IsIntegralHom _ _ h2 inferInstance
  rw [hrange]
  exact o.left.isClosedMap.isClosed_range

/-- The orbit of a fixed rational point is closed. -/
theorem isClosed_orbit_of_fixed [IsAlgClosed K] (V : Over 𝐒) [LocallyOfFiniteType V.hom]
    [ModObj 𝔾 V] (q : 𝟙_ (Over 𝐒) ⟶ V)
    (hfix : ∀ (C : Type u) [CommRing C] [Algebra K C] (t : Scheme.asOver (Spec (CommRingCat.of C)) 𝐒 ⟶ 𝔾),
      t • (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ q) = toUnit _ ≫ q) :
    IsClosed (Set.range (TauCeti.orbitMap 𝔾 q).left.base) := by
  obtain ⟨t, htiso, -⟩ := exists_universal_point K
  let x : 𝐓 ⟶ V := toUnit 𝐓 ≫ q
  have hrange : Set.range (TauCeti.orbitMap 𝔾 q).left.base =
      {x.left (IsLocalRing.closedPoint K)} := by
    have h1 : Function.Surjective t.left.base := t.left.surjective
    have h2 : t ≫ TauCeti.orbitMap 𝔾 q = toUnit 𝐂 ≫ q :=
      (TauCeti.comp_orbitMap 𝔾 t q).trans (hfix ℭ t)
    have hnon : Nonempty (Spec (CommRingCat.of ℭ)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum ℭ))
    have h3 : Set.range (TauCeti.orbitMap 𝔾 q).left.base = Set.range (toUnit 𝐂 ≫ q).left.base := by
      rw [← h2]
      change _ = Set.range ((TauCeti.orbitMap 𝔾 q).left.base ∘ t.left.base)
      rw [h1.range_comp]
    have h4 : ∀ c, (toUnit 𝐂 ≫ q).left c = x.left (IsLocalRing.closedPoint K) := fun c =>
      congrArg q.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
    rw [h3]
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      exact h4 c
    · rintro rfl
      obtain ⟨c⟩ := hnon
      exact ⟨c, h4 c⟩
  rw [hrange]
  exact ((pointEquivClosedPoint V.hom) ⟨x.left,
    (Over.w x).trans (Spec.map_id (CommRingCat.of K))⟩).2

/-- Let `V` be an affine scheme with an action of `𝔾ₘ` and an affine good quotient, and `q` a
rational point. A point `t` of `𝔾ₘ` with `t ^ d = 1` for all weights `d` of functions which do not
vanish at `q` fixes `q`. -/
theorem smul_unitPoint_of_weights (V Q : Over 𝐒) [IsAffine V.left] [IsAffine Q.left]
    [ModObj 𝔾 V] (π : V ⟶ Q) (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (q : 𝟙_ (Over 𝐒) ⟶ V) (C : Type u) [CommRing C] [Algebra K C]
    (t : Scheme.asOver (Spec (CommRingCat.of C)) 𝐒 ⟶ 𝔾)
    (hq : ∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 →
      multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) t ^ d = 1) :
    t • (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ q) = toUnit _ ≫ q := by
  classical
  let := V.hom.hironaka_sectionsAlgebra ⊤
  have halg := specMap_sectionsAlgebra_top K V
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := π.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q π hinv hgood fun r => rfl
  obtain ⟨q₀, hq₀, hne, -⟩ := exists_value_unitPoint K V halg q
  have hv := hq₀ C
  refine point_ext_of_appTop V halg fun a => ?_
  rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hw := (h𝒜 d _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 a d))
  rw [isWeightFunction_iff.mp hw C t _ _ (hv _), hv]
  congr 1
  by_cases h : q.left.appTop (DirectSum.decompose 𝒜 a d : Γ(V.left, ⊤)) = 0
  · rw [(hne _).mp h, map_zero, mul_zero]
  · rw [hq d _ hw h, Units.val_one, one_mul]

/-- Let `V` be an affine scheme with an action of `𝔾ₘ` and an affine good quotient, and `q` a
rational point. If the weights of the functions which do not vanish at `q` are closed under
negation, then the orbit of `q` is closed. -/
theorem isClosed_orbit_of_symmetric_weights [IsAlgClosed K] (V Q : Over 𝐒) [IsAffine V.left]
    [IsAffine Q.left] [LocallyOfFiniteType V.hom] [ModObj 𝔾 V] (π : V ⟶ Q)
    (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (q : 𝟙_ (Over 𝐒) ⟶ V)
    (hq : ∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 →
      ∃ b, IsWeightFunction K V (-d) b ∧ q.left.appTop b ≠ 0) :
    IsClosed (Set.range (TauCeti.orbitMap 𝔾 q).left.base) := by
  by_cases hd : ∃ d a, d ≠ 0 ∧ IsWeightFunction K V d a ∧ q.left.appTop a ≠ 0
  · obtain ⟨d, a, hd0, ha, hqa⟩ := hd
    obtain ⟨b, hb, hqb⟩ := hq d a ha hqa
    obtain ⟨n, hn | hn⟩ := d.eq_nat_or_neg
    · subst hn
      exact isClosed_orbit_of_weight_pair K V q (m := n) (by lia) ha hb hqa hqb
    · subst hn
      rw [neg_neg] at hb
      exact isClosed_orbit_of_weight_pair K V q (m := n) (by lia) hb ha hqb hqa
  · refine isClosed_orbit_of_fixed K V q fun C _ _ t =>
      smul_unitPoint_of_weights K V Q π hinv hgood q C t fun d a ha hqa => ?_
    have h0 : d = 0 := by
      by_contra h
      exact hd ⟨d, a, h, ha, hqa⟩
    rw [h0, zpow_zero]

end HodgeAtoms

module

public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Opens

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- At a marked point of a pointed prestable curve over a field, the stalk ideal of the marking's
kernel ideal sheaf is the maximal ideal of the local ring. -/
theorem pointedPrestableFamily_marking_stalkIdeal_eq_maximalIdeal
    {K : Type u} [Field K] {m : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) m) (idx : Fin m) :
    let p := P.marking idx (IsLocalRing.closedPoint K)
    (P.marking idx).ker.stalkIdeal p =
      IsLocalRing.maximalIdeal (P.total.presheaf.stalk p) := by
  intro p
  have := P.prestableFamily
  have : IsClosedImmersion (P.marking idx) :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id P.toBase (P.marking idx)
      (P.marking_comp_toBase idx)
  rw [← Scheme.Hom.ker_stalkMap_of_isClosedImmersion (P.marking idx) (IsLocalRing.closedPoint K)]
  let e : (Spec (.of K)).presheaf.stalk (IsLocalRing.closedPoint K) ≅ CommRingCat.of K :=
    AlgebraicGeometry.stalkClosedPointIso (.of K)
  let ψ : P.total.presheaf.stalk p →+* K :=
    ((P.marking idx).stalkMap (IsLocalRing.closedPoint K) ≫ e.hom).hom
  have h1 : IsLocalHom ((P.marking idx).stalkMap (IsLocalRing.closedPoint K)).hom :=
    (P.marking idx).toLRSHom.prop (IsLocalRing.closedPoint K)
  have hloc : IsLocalHom ψ := ⟨fun a ha => by
    have ha1 : IsUnit (((P.marking idx).stalkMap (IsLocalRing.closedPoint K)).hom a) := by
      have h2 := ha.map e.inv.hom
      have heq : e.inv.hom (ψ a) =
          ((P.marking idx).stalkMap (IsLocalRing.closedPoint K)).hom a := by
        change (((P.marking idx).stalkMap (IsLocalRing.closedPoint K) ≫
          e.hom ≫ e.inv).hom) a = _
        rw [Iso.hom_inv_id, Category.comp_id]
      rwa [heq] at h2
    exact h1.map_nonunit a ha1⟩
  ext x
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hx
    have hψ : ψ x = 0 := by
      change e.hom.hom (((P.marking idx).stalkMap (IsLocalRing.closedPoint K)).hom x) = 0
      rw [hx, map_zero]
    intro hu
    have hu' : IsUnit (ψ x) := hu.map ψ
    rw [hψ] at hu'
    exact not_isUnit_zero hu'
  · intro hnu
    have hψnu : ¬ IsUnit (ψ x) := fun hu => hnu (hloc.map_nonunit x hu)
    have hψ0 : ψ x = 0 := by
      by_contra hne
      exact hψnu (isUnit_iff_ne_zero.mpr hne)
    change e.hom.hom (((P.marking idx).stalkMap (IsLocalRing.closedPoint K)).hom x) = 0 at hψ0
    have hinj := (ConcreteCategory.bijective_of_isIso e.hom).1
    exact hinj (hψ0.trans (map_zero e.hom.hom).symm)

/-- Over a field, the neighborhood-level contact-order-at-least-`j` condition for an effective
Cartier divisor `D` at a marking `idx` is equivalent to the stalk ideal of `D.comap f` at the
marked point being contained in the `j`-th power of the maximal ideal. -/
theorem pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
    {K : Type u} [Field K] {W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) m) (idx : Fin m)
    (f : P.total ⟶ W) (D : W.IdealSheafData) (hD : D.IsEffectiveCartier) (j : ℕ) :
    let p := P.marking idx (IsLocalRing.closedPoint K)
    (∃ Ω : P.total.Opens, Set.range (P.marking idx) ⊆ (Ω : Set P.total) ∧
      ∀ W' : P.total.affineOpens, W'.val ≤ Ω →
        (D.comap f).ideal W' ≤ ((P.marking idx).ker ^ j).ideal W') ↔
    (D.comap f).stalkIdeal p ≤
      IsLocalRing.maximalIdeal (P.total.presheaf.stalk p) ^ j := by
  intro p
  have hmax : IsLocalRing.maximalIdeal (P.total.presheaf.stalk p) ^ j =
      ((P.marking idx).ker ^ j).stalkIdeal p := by
    rw [Scheme.IdealSheafData.stalkIdeal_pow,
      pointedPrestableFamily_marking_stalkIdeal_eq_maximalIdeal P idx]
  rw [hmax]
  constructor
  · rintro ⟨Ω, hΩ, hle⟩
    have hpΩ : p ∈ Ω := hΩ ⟨IsLocalRing.closedPoint K, rfl⟩
    obtain ⟨U₀, hUaff, hpU, hUle⟩ := exists_isAffineOpen_mem_and_subset hpΩ
    let U : P.total.affineOpens := ⟨U₀, hUaff⟩
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map (D.comap f) U p hpU,
      Scheme.IdealSheafData.stalkIdeal_eq_map ((P.marking idx).ker ^ j) U p hpU]
    exact Ideal.map_mono (hle U hUle)
  · intro hstalk
    obtain ⟨V, hfpV, d, -, hd⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff D).mp hD (f p)
    obtain ⟨U₀, hUaff, hpU, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (X := P.total) (U := f ⁻¹ᵁ V.val) hfpV
    let U : P.total.affineOpens := ⟨U₀, hUaff⟩
    let g : Γ(P.total, U) := (f.appLE V.val U.val hUV).hom d
    have hD_U : (D.comap f).ideal U = Ideal.span {g} := by
      rw [Scheme.IdealSheafData.ideal_comap_of_le D f V U hUV, hd, Ideal.map_span,
        Set.image_singleton]
    have hg_mem : (P.total.presheaf.germ U.val p hpU).hom g ∈
        (((P.marking idx).ker ^ j).ideal U).map (P.total.presheaf.germ U.val p hpU).hom := by
      rw [← Scheme.IdealSheafData.stalkIdeal_eq_map ((P.marking idx).ker ^ j) U p hpU]
      apply hstalk
      rw [Scheme.IdealSheafData.stalkIdeal_eq_map (D.comap f) U p hpU, hD_U]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton g))
    let : Algebra Γ(P.total, U) (P.total.presheaf.stalk p) :=
      P.total.presheaf.algebra_section_stalk ⟨p, hpU⟩
    have : IsLocalization.AtPrime (P.total.presheaf.stalk p)
        (U.property.primeIdealOf ⟨p, hpU⟩).asIdeal :=
      U.property.isLocalization_stalk ⟨p, hpU⟩
    obtain ⟨r, hrM, hrg⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (U.property.primeIdealOf ⟨p, hpU⟩).asIdeal.primeCompl
        (P.total.presheaf.stalk p)
        (((P.marking idx).ker ^ j).ideal U) g).mp hg_mem
    have hpr : p ∈ P.total.basicOpen r :=
      (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨p, hpU⟩ r).mpr hrM
    refine ⟨P.total.basicOpen r, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      have hq : q = IsLocalRing.closedPoint K := Subsingleton.elim q _
      rw [hq]
      exact hpr
    · intro W' hW'
      have hW'U : W'.val ≤ U.val := hW'.trans (P.total.basicOpen_le r)
      have hW'U_aff : W' ≤ U := hW'U
      let res : Γ(P.total, U) →+* Γ(P.total, W') :=
        (P.total.presheaf.map (homOfLE hW'U).op).hom
      have hunit : IsUnit (res r) :=
        Scheme.isUnit_res_of_le_basicOpen P.total r hW'
      rw [← (D.comap f).map_ideal hW'U_aff, hD_U, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem, ← ((P.marking idx).ker ^ j).map_ideal hW'U_aff]
      have hmem : res r * res g ∈ (((P.marking idx).ker ^ j).ideal U).map res := by
        rw [← map_mul]
        exact Ideal.mem_map_of_mem res hrg
      obtain ⟨u, hu⟩ := hunit
      have heq : res g = (u⁻¹ : Γ(P.total, W')ˣ) * (res r * res g) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      change res g ∈ (((P.marking idx).ker ^ j).ideal U).map res
      rw [heq]
      exact Ideal.mul_mem_left _ _ hmem

/-- Krull-intersection criterion for infinite contact: if the stalk ideal of `D.comap f` at a
marked point of a pointed prestable curve over a field lies in every power of the maximal ideal,
then that stalk ideal is zero. -/
theorem pointedPrestableFamily_stalkIdeal_eq_bot_of_forall_le_pow
    {K : Type u} [Field K] {W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) m) (idx : Fin m)
    (f : P.total ⟶ W) (D : W.IdealSheafData)
    (h : ∀ j : ℕ, (D.comap f).stalkIdeal (P.marking idx (IsLocalRing.closedPoint K)) ≤
      IsLocalRing.maximalIdeal
        (P.total.presheaf.stalk (P.marking idx (IsLocalRing.closedPoint K))) ^ j) :
    (D.comap f).stalkIdeal (P.marking idx (IsLocalRing.closedPoint K)) = ⊥ := by
  have := P.prestableFamily
  have : IsLocallyNoetherian P.total :=
    LocallyOfFiniteType.isLocallyNoetherian P.toBase
  have : IsNoetherianRing (P.total.presheaf.stalk (P.marking idx (IsLocalRing.closedPoint K))) :=
    inferInstance
  have hle : (D.comap f).stalkIdeal (P.marking idx (IsLocalRing.closedPoint K)) ≤
      ⨅ j : ℕ, IsLocalRing.maximalIdeal
        (P.total.presheaf.stalk (P.marking idx (IsLocalRing.closedPoint K))) ^ j :=
    le_iInf h
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal _)
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top] at hle
  exact le_bot_iff.mp hle

/-- Field base-change invariance of stalk contact order: pulling back a pointed prestable curve
over `Spec K` along a field extension `Spec L ⟶ Spec K` preserves both containment of the
pulled-back divisor stalk ideal in every power of the maximal ideal and vanishing of that stalk
ideal. -/
theorem pointedPrestableFamily_contact_stalkIdeal_baseChange
    {K L : Type u} [Field K] [Field L] {W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) m) (idx : Fin m)
    (f : P.total ⟶ W) (D : W.IdealSheafData)
    (φ : Spec (.of L) ⟶ Spec (.of K)) :
    let P' := P.pullback φ
    let fst := Limits.pullback.fst P.toBase φ
    let p := P.marking idx (IsLocalRing.closedPoint K)
    let p' := P'.marking idx (IsLocalRing.closedPoint L)
    (∀ j : ℕ,
      (D.comap (fst ≫ f)).stalkIdeal p' ≤
        IsLocalRing.maximalIdeal (P'.total.presheaf.stalk p') ^ j ↔
      (D.comap f).stalkIdeal p ≤
        IsLocalRing.maximalIdeal (P.total.presheaf.stalk p) ^ j) ∧
    ((D.comap (fst ≫ f)).stalkIdeal p' = ⊥ ↔ (D.comap f).stalkIdeal p = ⊥) := by
  intro P' fst p p'
  have := P.prestableFamily
  have : IsClosedImmersion (P.marking idx) :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id P.toBase (P.marking idx)
      (P.marking_comp_toBase idx)
  have hisPullback : IsPullback ((P.pullback φ).marking idx) φ
      (Limits.pullback.fst P.toBase φ) (P.marking idx) := by
    dsimp only [PointedPrestableFamily.pullback]
    refine ⟨⟨Limits.pullback.lift_fst _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      exact s.fst ≫ Limits.pullback.snd P.toBase φ
    · intro s
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst]
        calc
          (s.fst ≫ Limits.pullback.snd P.toBase φ) ≫ φ ≫ P.marking idx
              = s.fst ≫ (Limits.pullback.snd P.toBase φ ≫ φ) ≫ P.marking idx := by
                simp only [Category.assoc]
          _ = s.fst ≫ (Limits.pullback.fst P.toBase φ ≫ P.toBase) ≫ P.marking idx := by
                rw [Limits.pullback.condition]
          _ = (s.fst ≫ Limits.pullback.fst P.toBase φ) ≫ P.toBase ≫ P.marking idx := by
                simp only [Category.assoc]
          _ = (s.snd ≫ P.marking idx) ≫ P.toBase ≫ P.marking idx := by
                rw [s.condition]
          _ = s.snd ≫ (P.marking idx ≫ P.toBase) ≫ P.marking idx := by
                simp only [Category.assoc]
          _ = s.snd ≫ P.marking idx := by
                rw [P.marking_comp_toBase, Category.id_comp]
          _ = s.fst ≫ Limits.pullback.fst P.toBase φ := s.condition.symm
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
    · intro s
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, s.condition,
        Category.assoc, P.marking_comp_toBase, Category.comp_id]
    · intro s u hu _
      rw [← hu, Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
  have : Flat φ := by
    refine Flat.of_stalkMap φ fun x => ?_
    have hpt : φ x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    let e : (Spec (.of K)).presheaf.stalk (φ x) ≅ CommRingCat.of K :=
      (eqToIso (congrArg (Spec (.of K)).presheaf.stalk hpt)) ≪≫
        AlgebraicGeometry.stalkClosedPointIso (.of K)
    have h1 : (e.hom).hom.Flat := by
      let : Algebra ((Spec (.of K)).presheaf.stalk (φ x)) K := e.hom.hom.toAlgebra
      let eqv : ((Spec (.of K)).presheaf.stalk (φ x)) ≃ₗ[(Spec (.of K)).presheaf.stalk (φ x)] K :=
        { e.commRingCatIsoToRingEquiv.toAddEquiv with
          map_smul' := fun r s => map_mul e.hom.hom r s }
      exact Module.Flat.of_linearEquiv eqv.symm
    have h2 : (e.inv ≫ φ.stalkMap x).hom.Flat := by
      let : Algebra K ((Spec (.of L)).presheaf.stalk x) := (e.inv ≫ φ.stalkMap x).hom.toAlgebra
      change Module.Flat K ((Spec (.of L)).presheaf.stalk x)
      infer_instance
    have hcomp : (φ.stalkMap x).hom = (e.inv ≫ φ.stalkMap x).hom.comp e.hom.hom := by
      change (φ.stalkMap x).hom = (e.hom ≫ e.inv ≫ φ.stalkMap x).hom
      rw [Iso.hom_inv_id_assoc]
    rw [hcomp]
    exact RingHom.Flat.comp h1 h2
  have : Flat fst := inferInstance
  have hle_congr : ∀ (j : ℕ) {a b : P.total}, a = b →
      ((D.comap f).stalkIdeal a ≤ IsLocalRing.maximalIdeal (P.total.presheaf.stalk a) ^ j ↔
       (D.comap f).stalkIdeal b ≤ IsLocalRing.maximalIdeal (P.total.presheaf.stalk b) ^ j) := by
    rintro j a _ rfl; rfl
  have hbot_congr : ∀ {a b : P.total}, a = b →
      ((D.comap f).stalkIdeal a = ⊥ ↔ (D.comap f).stalkIdeal b = ⊥) := by
    rintro a _ rfl; rfl
  let ptL : Spec (.of L) := IsLocalRing.closedPoint L
  let ptK : Spec (.of K) := IsLocalRing.closedPoint K
  let q' : ↥(Limits.pullback P.toBase φ) := P'.marking idx ptL
  have hfst_q' : fst q' = p := by
    have hcomp : P'.marking idx ≫ fst = φ ≫ P.marking idx :=
      Limits.pullback.lift_fst _ _ _
    have h1 : fst q' = (P'.marking idx ≫ fst) ptL := rfl
    rw [h1, hcomp]
    change P.marking idx (φ ptL) = P.marking idx ptK
    have hq : φ ptL = ptK := Subsingleton.elim _ _
    rw [hq]
  let : Algebra (P.total.presheaf.stalk (fst q'))
      ((Limits.pullback P.toBase φ).presheaf.stalk q') :=
    (fst.stalkMap q').hom.toAlgebra
  have : Module.Flat (P.total.presheaf.stalk (fst q'))
      ((Limits.pullback P.toBase φ).presheaf.stalk q') :=
    Flat.stalkMap fst q'
  have : IsLocalHom (algebraMap (P.total.presheaf.stalk (fst q'))
      ((Limits.pullback P.toBase φ).presheaf.stalk q')) :=
    fst.toLRSHom.prop q'
  have : Module.FaithfullyFlat (P.total.presheaf.stalk (fst q'))
      ((Limits.pullback P.toBase φ).presheaf.stalk q') :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hD_map : (D.comap (fst ≫ f)).stalkIdeal q' =
      ((D.comap f).stalkIdeal (fst q')).map
        (algebraMap (P.total.presheaf.stalk (fst q'))
          ((Limits.pullback P.toBase φ).presheaf.stalk q')) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.stalkIdeal_comap]
    rfl
  have hm_map : IsLocalRing.maximalIdeal ((Limits.pullback P.toBase φ).presheaf.stalk q') =
      (IsLocalRing.maximalIdeal (P.total.presheaf.stalk (fst q'))).map
        (algebraMap (P.total.presheaf.stalk (fst q'))
          ((Limits.pullback P.toBase φ).presheaf.stalk q')) := by
    have h1 : (P'.marking idx).ker.stalkIdeal q' =
        IsLocalRing.maximalIdeal ((Limits.pullback P.toBase φ).presheaf.stalk q') :=
      pointedPrestableFamily_marking_stalkIdeal_eq_maximalIdeal P' idx
    have h2 : (P.marking idx).ker.stalkIdeal (fst q') =
        IsLocalRing.maximalIdeal (P.total.presheaf.stalk (fst q')) := by
      have h2' := pointedPrestableFamily_marking_stalkIdeal_eq_maximalIdeal P idx
      have hcongr : ∀ {a b : P.total} (hab : a = b),
          (P.marking idx).ker.stalkIdeal b = IsLocalRing.maximalIdeal (P.total.presheaf.stalk b) →
          (P.marking idx).ker.stalkIdeal a = IsLocalRing.maximalIdeal (P.total.presheaf.stalk a) := by
        rintro a _ rfl h; exact h
      exact hcongr hfst_q' h2'
    rw [← h1, ← h2]
    exact (congrArg (fun I : (Limits.pullback P.toBase φ).IdealSheafData => I.stalkIdeal q')
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (P.marking idx) hisPullback)).trans
      (Scheme.IdealSheafData.stalkIdeal_comap (P.marking idx).ker fst q')
  have hiff : ∀ (I J : Ideal (P.total.presheaf.stalk (fst q'))),
      I.map (algebraMap _ ((Limits.pullback P.toBase φ).presheaf.stalk q')) ≤
        J.map (algebraMap _ ((Limits.pullback P.toBase φ).presheaf.stalk q')) ↔ I ≤ J := by
    intro I J
    constructor
    · intro hle
      have h1 := Ideal.comap_mono (f := algebraMap (P.total.presheaf.stalk (fst q'))
        ((Limits.pullback P.toBase φ).presheaf.stalk q')) hle
      rwa [Ideal.comap_map_eq_self_of_faithfullyFlat I,
        Ideal.comap_map_eq_self_of_faithfullyFlat J] at h1
    · exact Ideal.map_mono
  constructor
  · intro j
    rw [← hle_congr j hfst_q']
    change (D.comap (fst ≫ f)).stalkIdeal q' ≤
      IsLocalRing.maximalIdeal ((Limits.pullback P.toBase φ).presheaf.stalk q') ^ j ↔ _
    rw [hD_map, hm_map, ← Ideal.map_pow]
    exact hiff _ _
  · rw [← hbot_congr hfst_q']
    change (D.comap (fst ≫ f)).stalkIdeal q' = ⊥ ↔ _
    rw [← le_bot_iff, ← le_bot_iff, hD_map,
      ← Ideal.map_bot (f := algebraMap (P.total.presheaf.stalk (fst q'))
        ((Limits.pullback P.toBase φ).presheaf.stalk q'))]
    exact hiff _ ⊥

end HodgeAtoms

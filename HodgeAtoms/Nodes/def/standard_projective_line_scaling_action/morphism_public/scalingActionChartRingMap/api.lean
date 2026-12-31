module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap

/-!
# The standard scaling action on the projective line

The construction uses the two standard Proj charts, pulled back to the product with
the rank-one split torus on a singleton index type. The normalized homogeneous
coordinates are `[1:a t]` and `[a⁻¹ s:1]`. Projective space is the existing base change of Proj.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "hT" => TauCeti.DiagonalizableGroup.groupScheme_X_left k
  (TauCeti.SplitTorus.characterGroup index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{u} ℤ
local notation "𝒜" => homogeneousSubmodule (Fin 2) ℤᵘ
local notation "A" => MvPolynomial (Fin 2) ℤᵘ

local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → A) (fun i => isHomogeneous_X _ i) (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) ℤᵘ)).openCover
local notation "q" => (pullback.snd (T).hom (P).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))
local notation "𝒱" => (𝒰).pullback₁ q




/-- On the chart intersection, `[1:a t]` and `[a⁻¹ s:1]` define the same
projective point, since `s t = 1` and the two torus characters are inverse. -/
@[blueprint "def.standard_projective_line_scaling_action.overlap"]
theorem scalingActionChartMap_overlap (i j : Fin 2) :
    pullback.fst ((𝒱).f i) ((𝒱).f j) ≫ scalingActionChartMap (k := k) (index := index) i =
      pullback.snd ((𝒱).f i) ((𝒱).f j) ≫ scalingActionChartMap (k := k) (index := index) j := by
  by_cases h : i = j
  · subst j
    let : IsOpenImmersion ((𝒱).f i) := Scheme.Cover.map_prop (𝒱) i
    have hdiag : pullback.fst ((𝒱).f i) ((𝒱).f i) =
        pullback.snd ((𝒱).f i) ((𝒱).f i) := by
      apply (cancel_mono ((𝒱).f i)).mp
      exact pullback.condition
    rw [hdiag]
  · have hf0 : (X 0 : A) ∈ 𝒜 1 := isHomogeneous_X (ULift.{u} ℤ) 0
    have hg1 : (X 1 : A) ∈ 𝒜 1 := isHomogeneous_X (ULift.{u} ℤ) 1
    set f0 := (𝒱).f (0 : Fin 2) with hdef0
    set f1 := (𝒱).f (1 : Fin 2) with hdef1
    have alg1 : ∀ (R : Type u) [CommRing R] (c c' : R), c * c' = 1 →
        ∀ (e0 e1 : A →+* R), e0 (X 1) = c → (∀ n p, p ∈ 𝒜 n → e1 p = c' ^ n * e0 p) →
        ∀ (ρ0 : HomogeneousLocalization.Away 𝒜 (X 0 : A) →+* R)
          (ρ1 : HomogeneousLocalization.Away 𝒜 (X 1 : A) →+* R),
        (∀ n p (hp : p ∈ 𝒜 (n • 1)),
          ρ0 (HomogeneousLocalization.Away.mk 𝒜 hf0 n p hp) = e0 p) →
        (∀ n p (hp : p ∈ 𝒜 (n • 1)),
          ρ1 (HomogeneousLocalization.Away.mk 𝒜 hg1 n p hp) = e1 p) →
        ∃ h : HomogeneousLocalization.Away 𝒜 (X 0 * X 1 : A) →+* R,
          ρ0 = h.comp (HomogeneousLocalization.awayMap 𝒜 hg1 rfl) ∧
          ρ1 = h.comp (HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _)) := by
      intro R _ c c' hcc e0 e1 h01 hhom ρ0 ρ1 hρ0 hρ1
      classical
      let _ : Algebra (HomogeneousLocalization.Away 𝒜 (X 0)) (HomogeneousLocalization.Away 𝒜 (X 0 * X 1 : A)) :=
        (HomogeneousLocalization.awayMap 𝒜 hg1 rfl).toAlgebra
      have hloc := HomogeneousLocalization.Away.isLocalization_mul hf0 hg1
        (x := (X 0 * X 1 : A)) rfl (by norm_num : (1:ℕ) ≠ 0)
      have hρt : ρ0 (HomogeneousLocalization.Away.isLocalizationElem hf0 hg1) = c := by
        rw [HomogeneousLocalization.Away.isLocalizationElem, hρ0]
        simpa using h01
      have hu : IsUnit (ρ0 (HomogeneousLocalization.Away.isLocalizationElem hf0 hg1)) := by
        rw [hρt]; exact isUnit_iff_exists_inv.mpr ⟨c', hcc⟩
      let h : HomogeneousLocalization.Away 𝒜 (X 0 * X 1 : A) →+* R :=
        IsLocalization.Away.lift (HomogeneousLocalization.Away.isLocalizationElem hf0 hg1) hu
      have hh0 : h.comp (HomogeneousLocalization.awayMap 𝒜 hg1 rfl) = ρ0 :=
        IsLocalization.lift_comp _
      refine ⟨h, hh0.symm, ?_⟩
      ext z
      obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hg1 z
      rw [RingHom.comp_apply, hρ1]
      have hid : HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _)
            (HomogeneousLocalization.Away.mk 𝒜 hg1 n p hp) *
          (HomogeneousLocalization.awayMap 𝒜 hg1 rfl
            (HomogeneousLocalization.Away.isLocalizationElem hf0 hg1)) ^ n =
          HomogeneousLocalization.awayMap 𝒜 hg1 rfl
            (HomogeneousLocalization.Away.mk 𝒜 hf0 n p hp) := by
        ext
        simp only [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp; ring⟩
      have hz : h (HomogeneousLocalization.awayMap 𝒜 hg1 rfl
          (HomogeneousLocalization.Away.isLocalizationElem hf0 hg1)) = c := by
        rw [← hρt, ← hh0]; rfl
      have hk := congrArg h hid
      rw [map_mul, map_pow h, hz] at hk
      have hk2 : h (HomogeneousLocalization.awayMap 𝒜 hg1 rfl
            (HomogeneousLocalization.Away.mk 𝒜 hf0 n p hp)) = e0 p := by
        rw [← hρ0 n p hp, ← hh0]; rfl
      rw [hk2] at hk
      rw [hhom n p (by simpa using hp), ← hk]
      calc c' ^ n * (h _ * c ^ n) = h _ * (c * c') ^ n := by ring
        _ = _ := by rw [hcc, one_pow, mul_one]
    have hchart : ∀ (i : Fin 2) (n : ℕ) (p : A) (hp : p ∈ 𝒜 (n • 1)),
        scalingActionChartRingMap (k := k) (index := index) i (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
          eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
            (fun j => if j = i then 1 else
              ((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
                  (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1)) *
              ((𝒰).pullbackHom q i).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
                  (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
                    (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))))) p := by
      intro i n p hp
      have hlift : ∀ {R : Type u} [CommRing R] (f : A →+* R) (hf : f (X i) = 1)
          (n : ℕ) (p : A) (hp : p ∈ 𝒜 (n • 1)),
          ((IsLocalization.Away.lift (X i : A) (g := f) (by simp [hf]) :
              Localization.Away (X i : A) →+* R).comp
            (algebraMap (HomogeneousLocalization.Away 𝒜 (X i : A)) (Localization.Away (X i : A)) :
              HomogeneousLocalization.Away 𝒜 (X i : A) →+* Localization.Away (X i : A)))
            (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) = f p := by
        intro R _ f hf n p hp
        rw [RingHom.comp_apply]
        change IsLocalization.lift _ (Localization.mk p (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : A))) = _
        rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp [hf]
      unfold scalingActionChartRingMap
      exact hlift _ (by simp) n p hp
    have Lgen : ∀ {W V0 V1 : Scheme} {B0 B1 B01 : CommRingCat} {Z : Scheme}
          (ι0 : Spec B0 ⟶ Z) (ι1 : Spec B1 ⟶ Z) (r0 : B0 ⟶ Γ(V0, ⊤)) (r1 : B1 ⟶ Γ(V1, ⊤))
          (α0 : B0 ⟶ B01) (α1 : B1 ⟶ B01) (_ : Spec.map α0 ≫ ι0 = Spec.map α1 ≫ ι1)
          (g0 : W ⟶ V0) (g1 : W ⟶ V1) (h : B01 ⟶ Γ(W, ⊤))
          (_ : r0 ≫ g0.appTop = α0 ≫ h) (_ : r1 ≫ g1.appTop = α1 ≫ h),
          g0 ≫ (V0.toSpecΓ ≫ Spec.map r0 ≫ ι0) = g1 ≫ (V1.toSpecΓ ≫ Spec.map r1 ≫ ι1) := by
      intro W V0 V1 B0 B1 B01 Z ι0 ι1 r0 r1 α0 α1 hα g0 g1 h h0 h1
      have key : ∀ {V : Scheme} {B : CommRingCat} (index : Spec B ⟶ Z) (r : B ⟶ Γ(V, ⊤)) (g : W ⟶ V),
          g ≫ (V.toSpecΓ ≫ Spec.map r ≫ index) = W.toSpecΓ ≫ Spec.map (r ≫ g.appTop) ≫ index := by
        intro V B index r g
        rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp_assoc]
      rw [key, key, h0, h1, Spec.map_comp_assoc, Spec.map_comp_assoc, hα]
    have Lgen2 : ∀ {W V0 V1 Y : Scheme} (k0 : V0 ⟶ Y) (k1 : V1 ⟶ Y) (g0 : W ⟶ V0) (g1 : W ⟶ V1)
          (x y : Γ(Y, ⊤)), g0 ≫ k0 = g1 ≫ k1 → x * y = 1 →
          g0.appTop.hom (k0.appTop.hom x) * g1.appTop.hom (k1.appTop.hom y) = 1 := by
      intro W V0 V1 Y k0 k1 g0 g1 x y hk hxy
      have e0 : g0.appTop.hom (k0.appTop.hom x) = (g0 ≫ k0).appTop.hom x := by
        rw [Scheme.Hom.comp_appTop]; rfl
      have e1 : g1.appTop.hom (k1.appTop.hom y) = (g1 ≫ k1).appTop.hom y := by
        rw [Scheme.Hom.comp_appTop]; rfl
      rw [e0, e1, ← hk, ← map_mul, hxy, map_one]
    have Lgen3 : ∀ {W V0 V1 : Scheme} {B0 B1 B01 : CommRingCat} (α0 : B0 ⟶ B01) (α1 : B1 ⟶ B01)
          (w : W ⟶ Spec B01) (g0 : W ⟶ V0) (g1 : W ⟶ V1) (p0 : V0 ⟶ Spec B0) (p1 : V1 ⟶ Spec B1)
          (r0 : B0) (r1 : B1), g0 ≫ p0 = w ≫ Spec.map α0 → g1 ≫ p1 = w ≫ Spec.map α1 →
          α0 r0 * α1 r1 = 1 →
          g0.appTop.hom (p0.appTop.hom ((Scheme.ΓSpecIso B0).inv.hom r0)) *
            g1.appTop.hom (p1.appTop.hom ((Scheme.ΓSpecIso B1).inv.hom r1)) = 1 := by
      intro W V0 V1 B0 B1 B01 α0 α1 w g0 g1 p0 p1 r0 r1 h0 h1 hr
      have key : ∀ {V : Scheme} {B : CommRingCat} (α : B ⟶ B01) (g : W ⟶ V) (p : V ⟶ Spec B) (r : B),
          g ≫ p = w ≫ Spec.map α →
          g.appTop.hom (p.appTop.hom ((Scheme.ΓSpecIso B).inv.hom r)) =
            w.appTop.hom ((Scheme.ΓSpecIso B01).inv.hom (α r)) := by
        intro V B α g p r h
        have nat : (Spec.map α).appTop.hom ((Scheme.ΓSpecIso B).inv.hom r) =
            (Scheme.ΓSpecIso B01).inv.hom (α r) :=
          (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality α)) r).symm
        rw [← nat]
        have : g.appTop.hom (p.appTop.hom ((Scheme.ΓSpecIso B).inv.hom r)) =
            (g ≫ p).appTop.hom ((Scheme.ΓSpecIso B).inv.hom r) := rfl
        rw [this, h]
        rfl
      rw [key α0 g0 p0 r0 h0, key α1 g1 p1 r1 h1, ← map_mul, ← map_mul, hr, map_one, map_one]
    have scaleEval : ∀ (R : Type u) [CommRing R] (index : ULift.{u} ℤ →+* R) (v w : Fin 2 → R) (s : R),
        (∀ k, w k = s * v k) → ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)),
        p.IsHomogeneous n → eval₂Hom index w p = s ^ n * eval₂Hom index v p := by
      intro R _ index v w s hw n p hp
      rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg := hp.degree_eq_sum_deg_support hd
      simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i, d i = n := by
        rw [hdeg]
        exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm
      rw [hsum]
      ring
    have scaleRing : ∀ {R : Type u} [CommRing R] (e e' : A →+* R) (s : R),
          (∀ a, e' (C a) = e (C a)) → (∀ k, e' (X k) = s * e (X k)) →
          ∀ n p, p ∈ 𝒜 n → e' p = s ^ n * e p := by
      intro R _ e e' s hC hX n p hp
      have h1 : e = eval₂Hom (e.comp C) (fun k => e (X k)) := by
        apply MvPolynomial.ringHom_ext <;> simp
      have h2 : e' = eval₂Hom (e.comp C) (fun k => s * e (X k)) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [hC]
        · intro k; simp [hX]
      rw [h1, h2]
      exact scaleEval _ (e.comp C) (fun k => e (X k)) _ s (fun k => rfl) n p hp
    have Lhring : ∀ {Rv0 Rv1 Rw : CommRingCat} (Φ0 : Rv0 ⟶ Rw) (Φ1 : Rv1 ⟶ Rw)
          (ring0 : HomogeneousLocalization.Away 𝒜 (X 0 : A) →+* Rv0)
          (ring1 : HomogeneousLocalization.Away 𝒜 (X 1 : A) →+* Rv1)
          (fv0 : A →+* Rv0) (fv1 : A →+* Rv1),
          (∀ n p (hp : p ∈ 𝒜 (n • 1)),
            ring0 (HomogeneousLocalization.Away.mk 𝒜 hf0 n p hp) = fv0 p) →
          (∀ n p (hp : p ∈ 𝒜 (n • 1)),
            ring1 (HomogeneousLocalization.Away.mk 𝒜 hg1 n p hp) = fv1 p) →
          fv0 (X 0) = 1 → fv1 (X 1) = 1 →
          (∀ a : ULift.{u} ℤ, fv0 (C a) = ((a.down : ℤ) : Rv0)) →
          (∀ a : ULift.{u} ℤ, fv1 (C a) = ((a.down : ℤ) : Rv1)) →
          ∀ a0 t0 : Rv0, ∀ a1 t1 : Rv1, fv0 (X 1) = a0 * t0 → fv1 (X 0) = a1 * t1 →
          Φ0.hom a0 * Φ1.hom a1 = 1 → Φ0.hom t0 * Φ1.hom t1 = 1 →
          ∃ h : CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X 0 * X 1 : A)) ⟶ Rw,
            CommRingCat.ofHom ring0 ≫ Φ0 =
              CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg1 rfl) ≫ h ∧
            CommRingCat.ofHom ring1 ≫ Φ1 =
              CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _)) ≫ h := by
      intro Rv0 Rv1 Rw Φ0 Φ1 ring0 ring1 fv0 fv1 h0 h1 h00 h11 hC0 hC1 a0 t0 a1 t1 e0 e1 hat1 hat2
      have hprod : Φ0.hom (fv0 (X 1)) * Φ1.hom (fv1 (X 0)) = 1 := by
        rw [e0, e1, map_mul, map_mul, mul_mul_mul_comm, hat1, hat2, one_mul]
      have hX : ∀ k : Fin 2, (Φ1.hom.comp fv1) (X k) = (Φ1.hom (fv1 (X 0))) * (Φ0.hom.comp fv0) (X k) := by
        intro k
        fin_cases k
        · simp [h00]
        · simp only [RingHom.comp_apply, Fin.mk_one]
          rw [h11, mul_comm, hprod]
          simp
      have hC : ∀ a, (Φ1.hom.comp fv1) (C a) = (Φ0.hom.comp fv0) (C a) := by
        intro a
        simp [hC0, hC1]
      have hhom := scaleRing (Φ0.hom.comp fv0) (Φ1.hom.comp fv1) (Φ1.hom (fv1 (X 0))) hC hX
      obtain ⟨h, hh0, hh1⟩ := alg1 Rw (Φ0.hom (fv0 (X 1))) (Φ1.hom (fv1 (X 0))) hprod
        (Φ0.hom.comp fv0) (Φ1.hom.comp fv1) rfl (fun n p hp => hhom n p hp)
        (Φ0.hom.comp ring0) (Φ1.hom.comp ring1)
        (fun n p hp => by simp [h0 n p hp]) (fun n p hp => by simp [h1 n p hp])
      exact ⟨CommRingCat.ofHom h, CommRingCat.hom_ext hh0, CommRingCat.hom_ext hh1⟩

    have Lw : ∀ {W V0 V1 Z : Scheme} {B0 B1 B01 : CommRingCat} (ι0 : Spec B0 ⟶ Z) (ι1 : Spec B1 ⟶ Z)
          (α0 : B0 ⟶ B01) (α1 : B1 ⟶ B01) [IsOpenImmersion ι0] [IsOpenImmersion ι1]
          (θ : pullback ι0 ι1 ≅ Spec B01) (g0 : W ⟶ V0) (g1 : W ⟶ V1)
          (p0 : V0 ⟶ Spec B0) (p1 : V1 ⟶ Spec B1),
          θ.hom ≫ Spec.map α0 = pullback.fst ι0 ι1 → θ.hom ≫ Spec.map α1 = pullback.snd ι0 ι1 →
          g0 ≫ p0 ≫ ι0 = g1 ≫ p1 ≫ ι1 →
          ∃ w : W ⟶ Spec B01, g0 ≫ p0 = w ≫ Spec.map α0 ∧ g1 ≫ p1 = w ≫ Spec.map α1 := by
      intro W V0 V1 Z B0 B1 B01 ι0 ι1 α0 α1 _ _ θ g0 g1 p0 p1 h0 h1 hc
      refine ⟨pullback.lift (g0 ≫ p0) (g1 ≫ p1) (by simpa using hc) ≫ θ.hom, ?_, ?_⟩
      · rw [Category.assoc, h0, pullback.lift_fst]
      · rw [Category.assoc, h1, pullback.lift_snd]
    have main01 :
        pullback.fst f0 f1 ≫ scalingActionChartMap (k := k) (index := index) (0 : Fin 2) =
          pullback.snd f0 f1 ≫ scalingActionChartMap (k := k) (index := index) (1 : Fin 2) := by
      have hcond : pullback.fst f0 f1 ≫
            (𝒰).pullbackHom q (0 : Fin 2) ≫ Proj.awayι 𝒜 (X (0 : Fin 2)) hf0 Nat.zero_lt_one =
          pullback.snd f0 f1 ≫
            (𝒰).pullbackHom q (1 : Fin 2) ≫ Proj.awayι 𝒜 (X (1 : Fin 2)) hg1 Nat.zero_lt_one := by
        have e0 : (𝒰).pullbackHom q (0 : Fin 2) ≫ Proj.awayι 𝒜 (X (0 : Fin 2)) hf0 Nat.zero_lt_one =
            f0 ≫ q := Scheme.Cover.pullbackHom_map _ _ _
        have e1 : (𝒰).pullbackHom q (1 : Fin 2) ≫ Proj.awayι 𝒜 (X (1 : Fin 2)) hg1 Nat.zero_lt_one =
            f1 ≫ q := Scheme.Cover.pullbackHom_map _ _ _
        rw [e0, e1, ← Category.assoc, pullback.condition, Category.assoc]
      obtain ⟨w, hw0, hw1⟩ := Lw (Proj.awayι 𝒜 (X (0 : Fin 2)) hf0 Nat.zero_lt_one)
        (Proj.awayι 𝒜 (X (1 : Fin 2)) hg1 Nat.zero_lt_one)
        (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg1 rfl))
        (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _)))
        (Proj.pullbackAwayιIso 𝒜 hf0 Nat.zero_lt_one hg1 Nat.zero_lt_one rfl)
        (pullback.fst f0 f1)
        (pullback.snd f0 f1)
        ((𝒰).pullbackHom q (0 : Fin 2)) ((𝒰).pullbackHom q (1 : Fin 2))
        (Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left 𝒜 hf0 Nat.zero_lt_one hg1 Nat.zero_lt_one rfl)
        (Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right 𝒜 hf0 Nat.zero_lt_one hg1 Nat.zero_lt_one rfl)
        hcond
      obtain ⟨a, t, hat1, hat2, hring⟩ : ∃ a t : ∀ i : Fin 2, ↑Γ((𝒱).X i, ⊤),
          (pullback.fst f0 f1).appTop.hom (a 0) *
            (pullback.snd f0 f1).appTop.hom (a 1) = 1 ∧
          (pullback.fst f0 f1).appTop.hom (t 0) *
            (pullback.snd f0 f1).appTop.hom (t 1) = 1 ∧
          ∀ i n p hp, scalingActionChartRingMap (k := k) (index := index) i
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
            eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
              (fun j => if j = i then 1 else a i * t i) p := by
        refine ⟨fun i => ((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1)),
          fun i => ((𝒰).pullbackHom q i).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
                (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i)))), ?_, ?_,
          fun i n p hp => hchart i n p hp⟩
        · refine Lgen2 ((𝒱).f (0 : Fin 2) ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT)
            ((𝒱).f (1 : Fin 2) ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT)
            (pullback.fst f0 f1)
            (pullback.snd f0 f1) _ _ ?_ ?_
          · rw [← Category.assoc, pullback.condition, Category.assoc]
          · have hmul : ∀ {S' : Type u} [CommRing S']
                (φ : MonoidAlgebra k (Multiplicative (index →₀ ℤ)) →+* S')
                (c d : Multiplicative (index →₀ ℤ)), c * d = 1 → φ (MonoidAlgebra.single c 1) *
                  φ (MonoidAlgebra.single d 1) = 1 := by
              intro S' _ φ c d hcd
              rw [← map_mul, MonoidAlgebra.single_mul_single, hcd, mul_one,
                ← MonoidAlgebra.one_def, map_one]
            exact hmul (Scheme.ΓSpecIso
              (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom _ _
              (by rw [← ofAdd_add, ← Finsupp.single_add]; simp)
        · refine Lgen3 (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg1 rfl))
            (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _))) w
            (pullback.fst f0 f1)
            (pullback.snd f0 f1)
            ((𝒰).pullbackHom q (0 : Fin 2)) ((𝒰).pullbackHom q (1 : Fin 2)) _ _ hw0 hw1 ?_
          have hr : HomogeneousLocalization.awayMap 𝒜 hg1 rfl
                (HomogeneousLocalization.Away.mk 𝒜 hf0 1 (X 1) (by simpa using hg1)) *
              HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _)
                (HomogeneousLocalization.Away.mk 𝒜 hg1 1 (X 0) (by simpa using hf0)) = 1 := by
            ext
            simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
              HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
            rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp; ring⟩
          exact hr
      obtain ⟨h, hh0, hh1⟩ := Lhring
        (pullback.fst f0 f1).appTop
        (pullback.snd f0 f1).appTop
        (scalingActionChartRingMap (k := k) (index := index) 0) (scalingActionChartRingMap (k := k) (index := index) 1)
        (eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
          (fun j => if j = (0 : Fin 2) then 1 else a 0 * t 0))
        (eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
          (fun j => if j = (1 : Fin 2) then 1 else a 1 * t 1))
        (fun n p hp => hring 0 n p hp) (fun n p hp => hring 1 n p hp)
        (by simp) (by simp) (fun a => by simp; rfl) (fun a => by simp; rfl) (a 0) (t 0) (a 1) (t 1)
        (by simp) (by simp) hat1 hat2
      refine Lgen (B01 := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X 0 * X 1 : A)))
        (Proj.awayι 𝒜 (X (0 : Fin 2)) hf0 Nat.zero_lt_one)
        (Proj.awayι 𝒜 (X (1 : Fin 2)) hg1 Nat.zero_lt_one)
        (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) 0)) (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) 1))
        (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg1 rfl))
        (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hf0 (mul_comm _ _)))
        ?_ _ _ h hh0 hh1
      exact (Proj.SpecMap_awayMap_awayι 𝒜 hf0 Nat.zero_lt_one hg1 rfl).trans
        (Proj.SpecMap_awayMap_awayι 𝒜 hg1 Nat.zero_lt_one hf0 (mul_comm _ _)).symm
    have hi : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
    · exact absurd rfl h
    · exact main01
    · have e1 := pullbackSymmetry_hom_comp_fst f1 f0
      have e2 := pullbackSymmetry_hom_comp_snd f1 f0
      calc _ = (pullbackSymmetry f1 f0).hom ≫
            pullback.snd f0 f1 ≫ scalingActionChartMap (k := k) (index := index) (1 : Fin 2) := by
            rw [← Category.assoc, e2]
        _ = (pullbackSymmetry f1 f0).hom ≫
            pullback.fst f0 f1 ≫ scalingActionChartMap (k := k) (index := index) (0 : Fin 2) := by
            rw [main01]
        _ = _ := by rw [← Category.assoc, e1]
    · exact absurd rfl h




end HodgeAtoms

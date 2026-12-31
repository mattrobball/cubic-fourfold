module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».gm_weight_function.zpow_independence
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FiniteType
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.good_quotient_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.graded_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.affine_section_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

universe u

set_option hygiene false in
local notation "𝔾" => (multiplicativeGroupScheme K).X

set_option hygiene false in
local notation "𝐒" => Spec (CommRingCat.of K)

set_option hygiene false in
local notation "𝐓" => (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K))

/-- Pulling back functions along a morphism over `K` is `K`-linear. -/
private theorem appTop_comp_algebraMap {K : Type u} [Field K] {W Y : Over 𝐒} [IsAffine W.left]
    [IsAffine Y.left] [Algebra K Γ(W.left, ⊤)] [Algebra K Γ(Y.left, ⊤)]
    (hW : Spec.map (CommRingCat.ofHom (algebraMap K Γ(W.left, ⊤))) = W.left.isoSpec.inv ≫ W.hom)
    (hY : Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, ⊤))) = Y.left.isoSpec.inv ≫ Y.hom)
    (f : W ⟶ Y) (c : K) :
    f.left.appTop (algebraMap K Γ(Y.left, ⊤) c) = algebraMap K Γ(W.left, ⊤) c := by
  have h : CommRingCat.ofHom (algebraMap K Γ(Y.left, ⊤)) ≫ f.left.appTop =
      CommRingCat.ofHom (algebraMap K Γ(W.left, ⊤)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hY, hW, Scheme.isoSpec_inv_naturality_assoc, Over.w f]
  exact ConcreteCategory.congr_hom h c

private theorem finiteType_of_locallyOfFiniteType {K : Type u} [Field K] {W : Over 𝐒}
    [IsAffine W.left] [LocallyOfFiniteType W.hom] [Algebra K Γ(W.left, ⊤)]
    (hW : Spec.map (CommRingCat.ofHom (algebraMap K Γ(W.left, ⊤))) =
      W.left.isoSpec.inv ≫ W.hom) : Algebra.FiniteType K Γ(W.left, ⊤) := by
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(W.left, ⊤)))) := by
    rw [hW]
    infer_instance
  exact RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)

/-- A `K`-point of `𝔾ₘ` fixing a `K`-point of `Y`, expressed by translations. -/
private theorem smul_eq_iff_translation {K : Type u} [Field K] {Y : Over 𝐒} [ModObj 𝔾 Y]
    (p : 𝟙_ (Over 𝐒) ⟶ Y) (g : (Spec (CommRingCat.of K)).asOver 𝐒 ⟶ 𝔾)
    (w : 𝟙_ (Over 𝐒) ⟶ (Spec (CommRingCat.of K)).asOver 𝐒) (hw : toUnit 𝐓 ≫ w = 𝟙 _) :
    g • (toUnit 𝐓 ≫ p) = toUnit 𝐓 ≫ p ↔
      p ≫ (TauCeti.translation Y (w ≫ g)).hom = p := by
  have h1 : toUnit 𝐓 ≫ p ≫ (TauCeti.translation Y (w ≫ g)).hom = g • (toUnit 𝐓 ≫ p) := by
    rw [← Category.assoc, TauCeti.comp_translation_hom, ← Category.assoc, hw, Category.id_comp]
  have h2 : w ≫ toUnit ((Spec (CommRingCat.of K)).asOver 𝐒) = 𝟙 (𝟙_ (Over 𝐒)) :=
    toUnit_unique _ _
  constructor
  · intro h
    have h3 := congrArg (fun k => w ≫ k) (h1.trans h)
    simpa only [← Category.assoc, h2, Category.id_comp] using h3
  · intro h
    rw [← h1, h]

/-- Luna's cartesian square when the equivariant morphism `V → X` is étale everywhere: over some
principal open of `Q_V` containing the image of `p`, the square from `V → X` to `Q_V → Q_X` is
cartesian. -/
theorem exists_isPullback_basicOpen_of_etale (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (V X QV QX : Over 𝐒) [IsAffine V.left] [IsAffine X.left] [IsAffine QV.left] [IsAffine QX.left]
    [LocallyOfFiniteType V.hom] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType QV.hom]
    [LocallyOfFiniteType QX.hom] [ModObj 𝔾 V] [ModObj 𝔾 X]
    (qV : V ⟶ QV) (hqV : (γ[𝔾, V]).left ≫ qV.left = (snd 𝔾 V).left ≫ qV.left)
    (hgoodV : affineGoodQuotient 𝔾 V QV inferInstance qV (by ext; exact hqV))
    (qX : X ⟶ QX) (hqX : (γ[𝔾, X]).left ≫ qX.left = (snd 𝔾 X).left ≫ qX.left)
    (hgoodX : affineGoodQuotient 𝔾 X QX inferInstance qX (by ext; exact hqX))
    (eta : V ⟶ X) [IsModHom 𝔾 eta] [Etale eta.left] (p : 𝟙_ (Over 𝐒) ⟶ V)
    (hclosed : IsClosed (Set.range (TauCeti.orbitMap 𝔾 (p ≫ eta)).left.base))
    (hstab : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾,
      p ≫ (TauCeti.translation V t).hom ≫ eta = p ≫ eta →
        p ≫ (TauCeti.translation V t).hom = p)
    (g : QV ⟶ QX) (hg : qV ≫ g = eta ≫ qX) :
    ∃ r : Γ(QV.left, ⊤), Set.range (p ≫ qV).left.base ⊆ (QV.left.basicOpen r : Set QV.left) ∧
      IsPullback ((qV.left ⁻¹ᵁ QV.left.basicOpen r).ι ≫ eta.left) (qV.left ∣_ QV.left.basicOpen r)
        qX.left ((QV.left.basicOpen r).ι ≫ g.left) := by
  classical
  let aV : Algebra K Γ(V.left, ⊤) := (Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).hom.toAlgebra
  let aX : Algebra K Γ(X.left, ⊤) := (Spec.preimage (X.left.isoSpec.inv ≫ X.hom)).hom.toAlgebra
  let aQV : Algebra K Γ(QV.left, ⊤) :=
    (Spec.preimage (QV.left.isoSpec.inv ≫ QV.hom)).hom.toAlgebra
  let aQX : Algebra K Γ(QX.left, ⊤) :=
    (Spec.preimage (QX.left.isoSpec.inv ≫ QX.hom)).hom.toAlgebra
  have hV : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) = V.left.isoSpec.inv ≫ V.hom :=
    Spec.map_preimage _
  have hX : Spec.map (CommRingCat.ofHom (algebraMap K Γ(X.left, ⊤))) = X.left.isoSpec.inv ≫ X.hom :=
    Spec.map_preimage _
  have hQV : Spec.map (CommRingCat.ofHom (algebraMap K Γ(QV.left, ⊤))) =
    QV.left.isoSpec.inv ≫ QV.hom := Spec.map_preimage _
  have hQX : Spec.map (CommRingCat.ofHom (algebraMap K Γ(QX.left, ⊤))) =
    QX.left.isoSpec.inv ≫ QX.hom := Spec.map_preimage _
  let bX : Algebra Γ(QX.left, ⊤) Γ(X.left, ⊤) := qX.left.appTop.hom.toAlgebra
  let bV : Algebra Γ(QV.left, ⊤) Γ(V.left, ⊤) := qV.left.appTop.hom.toAlgebra
  let bg : Algebra Γ(QX.left, ⊤) Γ(QV.left, ⊤) := g.left.appTop.hom.toAlgebra
  let be : Algebra Γ(X.left, ⊤) Γ(V.left, ⊤) := eta.left.appTop.hom.toAlgebra
  let bd : Algebra Γ(QX.left, ⊤) Γ(V.left, ⊤) :=
    (eta.left.appTop.hom.comp qX.left.appTop.hom).toAlgebra
  have t₁ : IsScalarTower Γ(QX.left, ⊤) Γ(X.left, ⊤) Γ(V.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgl : qV.left ≫ g.left = eta.left ≫ qX.left := congrArg CommaMorphism.left hg
  have t₂ : IsScalarTower Γ(QX.left, ⊤) Γ(QV.left, ⊤) Γ(V.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      have h := congrArg (fun k : V.left ⟶ QX.left => k.appTop c) hgl
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      exact h.symm
  have t₃ : IsScalarTower K Γ(QX.left, ⊤) Γ(X.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => (appTop_comp_algebraMap hX hQX qX c).symm
  have t₄ : IsScalarTower K Γ(QV.left, ⊤) Γ(V.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => (appTop_comp_algebraMap hV hQV qV c).symm
  have t₅ : IsScalarTower K Γ(X.left, ⊤) Γ(V.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => (appTop_comp_algebraMap hV hX eta c).symm
  have f₁ := finiteType_of_locallyOfFiniteType hV
  have f₂ := finiteType_of_locallyOfFiniteType hX
  have f₃ := finiteType_of_locallyOfFiniteType hQV
  have f₄ := finiteType_of_locallyOfFiniteType hQX
  have n₄ : IsNoetherianRing Γ(QX.left, ⊤) := Algebra.FiniteType.isNoetherianRing K _
  have het : Algebra.Etale Γ(X.left, ⊤) Γ(V.left, ⊤) :=
    RingHom.etale_algebraMap.mp (HasRingHomProperty.appTop @Etale eta.left inferInstance)
  obtain ⟨𝒜, _, h𝒜0, h𝒜⟩ := exists_gradedRing_of_affineGoodQuotient K X QX qX hqX hgoodX hX
    fun _ => rfl
  obtain ⟨ℬ, _, hℬ0, hℬ⟩ := exists_gradedRing_of_affineGoodQuotient K V QV qV hqV hgoodV hV
    fun _ => rfl
  let T : Over 𝐒 := (Spec (CommRingCat.of K)).asOver 𝐒
  let xp : T ⟶ V := toUnit T ≫ p
  obtain ⟨x, hx⟩ := exists_algHom_of_point V hV xp
  have hread : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
  have hcomp : ∀ (C : Type u) [CommRing C] [Algebra K C]
      (k : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ V) (a : Γ(X.left, ⊤)),
      (k ≫ eta).left.appTop a = k.left.appTop (eta.left.appTop a) := by
    intro C _ _ k a
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have hsmul : ∀ (C : Type u) [CommRing C] [Algebra K C]
      (h : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ 𝔾)
      (k : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ V), (h • k) ≫ eta = h • (k ≫ eta) :=
    fun C _ _ h k => (TauCeti.isModHom_iff_map_smul (G := 𝔾) eta).mp inferInstance _ h k
  let φK : Γ(X.left, ⊤) →ₐ[K] Γ(V.left, ⊤) := IsScalarTower.toAlgHom K _ _
  have hφ : ∀ d, ∀ a ∈ 𝒜 d, algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) a ∈ ℬ d := by
    intro d a ha
    rw [hℬ]
    intro C _ _ h k x' hx'
    have h1 := (h𝒜 d a).mp ha C h (k ≫ eta) (x'.comp φK) fun b => (hcomp C k b).trans (hx' _)
    rw [← hsmul, hcomp] at h1
    exact h1
  -- the value of a homogeneous function at the translates of the image of `p`
  have hval : ∀ (h : T ⟶ 𝔾) (d : ℤ), ∀ a ∈ 𝒜 d, (h • (xp ≫ eta)).left.appTop a =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv
        (((multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K) h ^ d : Kˣ) : K) *
          x (algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) a)) := by
    intro h d a ha
    exact (h𝒜 d a).mp ha K h (xp ≫ eta) (x.comp φK) fun b => (hcomp K xp b).trans (hx _)
  have hclosed' : ∀ y : Γ(X.left, ⊤) →ₐ[K] K,
      (∀ a, (∀ d, x (algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) (DirectSum.decompose 𝒜 a d)) = 0) →
        y a = 0) →
      ∃ t : Kˣ, ∀ d, ∀ a ∈ 𝒜 d,
        y a = ((t ^ d : Kˣ) : K) * x (algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) a) := by
    intro y hy
    obtain ⟨f, hf⟩ := exists_point_of_algHom X hX y
    have hvan : ∀ a : Γ(X.left, ⊤),
        (∀ h : T ⟶ 𝔾, (h • (toUnit T ≫ p ≫ eta)).left.appTop a = 0) → f.left.appTop a = 0 := by
      intro a ha
      have h1 := coefficients_eq_zero_of_forall_zpow K (DirectSum.decompose 𝒜 a).support
        (fun d => x (algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) (DirectSum.decompose 𝒜 a d))) (by
          intro t
          obtain ⟨h, rfl⟩ :=
            (multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)).surjective t
          have h2 := ha h
          rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum] at h2
          apply hread
          refine ((map_sum _ _ _).trans ?_).trans (map_zero _).symm
          refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h2
          rw [← Category.assoc]
          exact (hval h d _ (SetLike.coe_mem _)).symm)
      have h3 : y a = 0 := by
        apply hy
        intro d
        by_cases hd : d ∈ (DirectSum.decompose 𝒜 a).support
        · exact h1 d hd
        · rw [DFinsupp.notMem_support_iff.mp hd, ZeroMemClass.coe_zero, map_zero, map_zero]
      rw [hf, h3]
      exact map_zero _
    obtain ⟨h, hh⟩ := exists_smul_eq_of_closed_orbit K X (p ≫ eta) hclosed f hvan
    refine ⟨multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K) h, fun d a ha => ?_⟩
    apply hread
    rw [← hf, hh, ← Category.assoc]
    exact hval h d a ha
  obtain ⟨w, hw⟩ := exists_unit_to_fieldPoint K
  have hstab' : ∀ t : Kˣ,
      (∀ d, ∀ a ∈ 𝒜 d, ((t ^ d : Kˣ) : K) * x (algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) a) =
        x (algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) a)) →
      ∀ d, ∀ b ∈ ℬ d, ((t ^ d : Kˣ) : K) * x b = x b := by
    intro t ht d b hb
    obtain ⟨h, rfl⟩ := (multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)).surjective t
    have h1 : h • (xp ≫ eta) = xp ≫ eta := by
      apply point_ext_of_appTop X hX
      intro a
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [map_zero, map_zero]
      | add a a' ha ha' => rw [map_add, map_add, ha, ha']
      | @homogeneous i a =>
        rw [hval h i a a.2, ht i a a.2, hcomp, hx]
        rfl
    have h2 : p ≫ (TauCeti.translation V (w ≫ h)).hom = p := by
      apply hstab
      rw [TauCeti.translation_hom_comp, ← Category.assoc]
      exact (smul_eq_iff_translation (p ≫ eta) h w hw).mp (by
        rw [← Category.assoc]
        exact h1)
    have h3 : h • xp = xp := (smul_eq_iff_translation p h w hw).mpr h2
    apply hread
    have h4 := (hℬ d b).mp hb K h xp x hx
    rw [h3, hx] at h4
    exact h4.symm
  have hB₀ : Function.Injective (algebraMap Γ(QV.left, ⊤) Γ(V.left, ⊤)) :=
    (affineGoodQuotient_sectionwise 𝔾 V QV qV hqV hgoodV ⊤).1
  let ψ : Γ(X.left, ⊤) ⊗[Γ(QX.left, ⊤)] Γ(QV.left, ⊤) →+* Γ(V.left, ⊤) :=
    (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom Γ(QX.left, ⊤) Γ(X.left, ⊤) Γ(V.left, ⊤))
      (IsScalarTower.toAlgHom Γ(QX.left, ⊤) Γ(QV.left, ⊤) Γ(V.left, ⊤))).toRingHom
  have hψ : ∀ a b, ψ (a ⊗ₜ b) = algebraMap Γ(X.left, ⊤) Γ(V.left, ⊤) a *
      algebraMap Γ(QV.left, ⊤) Γ(V.left, ⊤) b :=
    fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ a b
  obtain ⟨r, hr, hbij⟩ := exists_away_bijective_of_graded_etale K 𝒜 h𝒜0 ℬ hℬ0 n₄ hφ hB₀ x hclosed'
    hstab' ψ hψ
  refine ⟨r, ?_, ?_⟩
  · have h1 : (xp ≫ qV).left.appTop r ≠ 0 := by
      have h2 : (xp ≫ qV).left.appTop r = xp.left.appTop (qV.left.appTop r) := by
        rw [Over.comp_left, Scheme.Hom.comp_appTop]
        rfl
      rw [h2, hx]
      exact fun h3 => hr (hread (h3.trans (map_zero _).symm))
    have h4 := not_not.mp ((fieldPoint_appTop_eq_zero_iff K (xp ≫ qV) r).not.mp h1)
    rintro _ ⟨y, rfl⟩
    have hy : y = (toUnit T).left (IsLocalRing.closedPoint K) := by
      have : Subsingleton (𝟙_ (Over 𝐒)).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      exact Subsingleton.elim _ _
    rw [hy]
    exact h4
  · refine isPullback_over_basicOpen_of_away_bijective eta.left qV.left qX.left g.left hgl.symm r
      rfl rfl ?_
    intro ψ' hψ' R S _ _ _ _ hR hS f hf
    have h1 : ψ' = ψ := by
      apply RingHom.ext
      intro t
      induction t using TensorProduct.inductionOn with
      | add y z hy hz => rw [map_add, map_add, hy, hz]
      | tmul a b => rw [hψ', hψ]; rfl
    rw [h1] at hf
    exact hbij R S f hf

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.closed_orbit
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.symmetric_weights

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable (K : Type u) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)

/-- Every homomorphism from the functions on an affine scheme over `K` to `K` is the evaluation at
a rational point. -/
theorem exists_unitPoint_of_algHom (V : Over 𝐒) [IsAffine V.left] [Algebra K Γ(V.left, ⊤)]
    (halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom) (y : Γ(V.left, ⊤) →ₐ[K] K) :
    ∃ q : 𝟙_ (Over 𝐒) ⟶ V, ∀ a, q.left.appTop a =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (y a) := by
  let q' : Spec (CommRingCat.of K) ⟶ V.left :=
    Spec.map (CommRingCat.ofHom y.toRingHom) ≫ V.left.isoSpec.inv
  have h1 : q' ≫ V.hom = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [Category.assoc, ← halg, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact y.commutes c
  have h0 : V.left.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(V.left, ⊤)).hom :=
    Scheme.toSpecΓ_appTop V.left
  have h2 : V.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(V.left, ⊤)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso Γ(V.left, ⊤)).hom, Iso.inv_hom_id, ← h0,
      ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    exact Scheme.Hom.id_appTop
  refine ⟨Over.homMk q' h1, fun a => ?_⟩
  change q'.appTop a = _
  rw [Scheme.Hom.comp_appTop, h2]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom y.toRingHom)) a).symm

/-- Let `V` be an affine scheme with an action of `𝔾ₘ` and an affine good quotient `π : V → Q`.
Every fibre of `π` over the image of a rational point contains a rational point `q` such that the
weights of the functions which do not vanish at `q` are closed under negation. (Its orbit is the
closed orbit of the fibre.) -/
theorem exists_point_symmetric_weights (V Q : Over 𝐒) [IsAffine V.left] [IsAffine Q.left]
    [ModObj 𝔾 V] (π : V ⟶ Q) (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (p : 𝟙_ (Over 𝐒) ⟶ V) :
    ∃ q : 𝟙_ (Over 𝐒) ⟶ V, q ≫ π = p ≫ π ∧
      ∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 →
        ∃ b, IsWeightFunction K V (-d) b ∧ q.left.appTop b ≠ 0 := by
  let := V.hom.hironaka_sectionsAlgebra ⊤
  have halg := specMap_sectionsAlgebra_top K V
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := π.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q π hinv hgood fun r => rfl
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Γ(V.left, ⊤) →ₐ[K] K, ∀ a, p.left.appTop a =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (p₀ a) := by
    let p₁ : Γ(V.left, ⊤) →+* K :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.comp p.left.appTop.hom
    have hp₁ : ∀ a, p.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of K)).inv (p₁ a) := fun a =>
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id _).symm
    refine ⟨{ p₁ with commutes' := fun c => ?_ }, hp₁⟩
    have h1 : V.hom.appLE ⊤ ⊤ le_top = V.hom.appTop := (Scheme.Hom.app_eq_appLE V.hom).symm
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (p.left.appTop
      (V.hom.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c))) = c
    rw [h1, ← CommRingCat.comp_apply V.hom.appTop, ← Scheme.Hom.comp_appTop, Over.w p]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id c
  have hK : ∀ c : K, algebraMap K Γ(V.left, ⊤) c ∈ 𝒜 0 := by
    intro c
    refine (h0 _).mpr ⟨Q.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c), ?_⟩
    have h1 : V.hom.appLE ⊤ ⊤ le_top = V.hom.appTop := (Scheme.Hom.app_eq_appLE V.hom).symm
    change _ = V.hom.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
    rw [h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w π]
  obtain ⟨y, hy0, hy⟩ := exists_algHom_symmetric_weights 𝒜 hK p₀
  obtain ⟨q, hq⟩ := exists_unitPoint_of_algHom K V halg y
  have hzero : ∀ a, q.left.appTop a ≠ 0 ↔ y a ≠ 0 := by
    intro a
    rw [hq]
    exact (map_ne_zero_iff _
      (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective)
  refine ⟨q, ?_, fun d a ha hqa => ?_⟩
  · apply Over.OverMorphism.ext
    refine ext_of_isAffine ?_
    ext r
    change q.left.appTop (π.left.appTop r) = p.left.appTop (π.left.appTop r)
    rw [hq, hp₀, hy0 _ ((h0 _).mpr ⟨r, rfl⟩)]
  · obtain ⟨b, hb, hyb⟩ := hy d a ((h𝒜 d a).mpr ha) ((hzero a).mp hqa)
    exact ⟨b, (h𝒜 _ b).mp hb, (hzero b).mpr hyb⟩

/-- A function of weight zero comes from the good quotient. -/
theorem exists_of_isWeightFunction_zero (V Q : Over 𝐒) [IsAffine V.left] [IsAffine Q.left]
    [ModObj 𝔾 V] (π : V ⟶ Q) (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (a : Γ(V.left, ⊤)) (ha : IsWeightFunction K V 0 a) : ∃ r, π.left.appTop r = a := by
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := π.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q π hinv hgood fun r => rfl
  exact (h0 a).mp ((h𝒜 0 a).mpr ha)

/-- Let `V` be an affine scheme with an action of `𝔾ₘ` and an affine good quotient, and `q` a
rational point such that the weights of the functions which do not vanish at `q` are multiples of
`k`. If `k ≠ 0` and `a` is a function of weight `k` which does not vanish at `q`, then every point
of `𝔾ₘ` that does not change the value of `a` at `q` fixes `q`; if `k = 0` every point does. -/
theorem translation_unitPoint_of_weights (V Q : Over 𝐒) [IsAffine V.left] [IsAffine Q.left]
    [ModObj 𝔾 V] (π : V ⟶ Q) (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (q : 𝟙_ (Over 𝐒) ⟶ V) (k : ℤ)
    (hk : ∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 → k ∣ d)
    (t : 𝟙_ (Over 𝐒) ⟶ 𝔾)
    (ht : k = 0 ∨ ∃ a, IsWeightFunction K V k a ∧ q.left.appTop a ≠ 0 ∧
      (q ≫ (TauCeti.translation V t).hom).left.appTop a = q.left.appTop a) :
    q ≫ (TauCeti.translation V t).hom = q := by
  let T : Over 𝐒 := Scheme.asOver (Spec (CommRingCat.of K)) 𝐒
  let := V.hom.hironaka_sectionsAlgebra ⊤
  have halg := specMap_sectionsAlgebra_top K V
  obtain ⟨q₀, hq₀, hne, -⟩ := exists_value_unitPoint K V halg q
  obtain ⟨u, hu, -⟩ := exists_unit_of_groupPoint K t
  let τ : Kˣ := multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K) (toUnit T ≫ t)
  have hsmul : toUnit T ≫ q ≫ (TauCeti.translation V t).hom =
      (toUnit T ≫ t) • (toUnit T ≫ q) := by
    rw [← Category.assoc, TauCeti.comp_translation_hom]
  have hτ : τ ^ k = 1 := by
    rcases ht with rfl | ⟨a, ha, hqa, hta⟩
    · exact zpow_zero _
    · have h1 := isWeightFunction_iff.mp ha K (toUnit T ≫ t) (toUnit T ≫ q) _ (hq₀ K a)
      rw [← hsmul, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hta,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left] at h1
      have h2 := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
        ((hq₀ K a).symm.trans h1)
      have h3 : q₀ a ≠ 0 := fun h => hqa ((hne a).mpr h)
      have h4 : ((τ ^ k : Kˣ) : K) = 1 := by
        refine mul_right_cancel₀ (b := q₀ a) h3 ?_
        rw [one_mul]
        exact h2.symm
      exact Units.ext h4
  have := epi_toUnit_specOver K
  rw [← cancel_epi (toUnit T), hsmul]
  refine smul_unitPoint_of_weights K V Q π hinv hgood q K (toUnit T ≫ t) fun d a ha hqa => ?_
  obtain ⟨j, rfl⟩ := hk d a ha hqa
  change τ ^ (k * j) = 1
  rw [zpow_mul, hτ, one_zpow]

end HodgeAtoms

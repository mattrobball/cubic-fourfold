module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import Hironaka.Scheme.Smooth.Origin
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Filtration
import Mathlib.Data.Int.Interval

/-!
# Chart valuations agree along a common étale refinement

Step of `intrinsic_valuation_chart_independent`: if two representable étale surjective charts
`p₁ : h_U₁ ⟶ S` and `p₂ : h_U₂ ⟶ S` with points `x₁`, `x₂` whose stalks are discrete valuation
rings have a common pointed étale refinement, then the composites of the chart pullbacks with the
orders `Ring.ordFrac` agree.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A flat local homomorphism `φ : A →+* B` from a discrete valuation ring `A` to a Noetherian
local ring `B` such that `𝔪_A B = 𝔪_B` is injective, makes `B` a domain and a discrete valuation
ring, and induces a ring homomorphism `Frac(A) →+* Frac(B)` extending `φ` and preserving
`Ring.ordFrac`. -/
private theorem dvr_ordFrac_of_flat_local {A B : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (φ : A →+* B) [IsLocalHom φ] (hFlat : φ.Flat)
    (hMax : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B) :
    ∃ (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (F : FractionRing A →+* FractionRing B),
      (∀ z : A, F (algebraMap A (FractionRing A) z) = algebraMap B (FractionRing B) (φ z)) ∧
      (∀ y : FractionRing A, Ring.ordFrac B (F y) = Ring.ordFrac A y) := by
  classical
  let : Algebra A B := φ.toAlgebra
  have : Module.Flat A B := hFlat
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hInj : Function.Injective φ := FaithfulSMul.algebraMap_injective A B
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hMaxA : IsLocalRing.maximalIdeal A = Ideal.span {ϖ₀} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ₀).mp hϖ₀
  have hMaxB : IsLocalRing.maximalIdeal B = Ideal.span {φ ϖ₀} := by
    rw [← hMax, hMaxA, Ideal.map_span, Set.image_singleton]
  have hπ_nzd : ∀ b : B, φ ϖ₀ * b = 0 → b = 0 := by
    have hmul_inj : Function.Injective (LinearMap.mulLeft A ϖ₀) := by
      intro x y hxy
      exact mul_left_cancel₀ hϖ₀.ne_zero hxy
    have hlT := Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      (LinearMap.mulLeft A ϖ₀) hmul_inj
    intro b hb
    have h1 : LinearMap.lTensor B (LinearMap.mulLeft A ϖ₀) (b ⊗ₜ[A] (1 : A)) =
        LinearMap.lTensor B (LinearMap.mulLeft A ϖ₀) (0 ⊗ₜ[A] (1 : A)) := by
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one,
        TensorProduct.zero_tmul, map_zero]
      have hsm : b ⊗ₜ[A] ϖ₀ = (φ ϖ₀ * b) ⊗ₜ[A] (1 : A) := by
        calc b ⊗ₜ[A] ϖ₀
            = b ⊗ₜ[A] (ϖ₀ • (1 : A)) := by rw [smul_eq_mul, mul_one]
          _ = (ϖ₀ • b) ⊗ₜ[A] (1 : A) := (TensorProduct.smul_tmul _ _ _).symm
          _ = (φ ϖ₀ * b) ⊗ₜ[A] (1 : A) := by rw [Algebra.smul_def]; rfl
      rw [hsm, hb, TensorProduct.zero_tmul]
    have h2 := hlT h1
    have h3 := congrArg (TensorProduct.rid A B) h2
    simpa using h3
  have hPow_nzd : ∀ (n : ℕ) (b : B), (φ ϖ₀) ^ n * b = 0 → b = 0 := by
    intro n
    induction n with
    | zero => intro b hb; simpa using hb
    | succ n ih =>
      intro b hb
      rw [pow_succ', mul_assoc] at hb
      exact ih b (hπ_nzd _ hb)
  have hFac : ∀ y : B, y ≠ 0 → ∃ (n : ℕ) (u : Bˣ), y = (φ ϖ₀) ^ n * (u : B) := by
    intro y hy
    have hInf : ⨅ n : ℕ, (IsLocalRing.maximalIdeal B) ^ n = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal B)
        (IsLocalRing.maximalIdeal.isMaximal B).ne_top
    have hNotAll : ¬ ∀ n : ℕ, y ∈ (IsLocalRing.maximalIdeal B) ^ n := by
      intro hall
      have hybot : y ∈ (⊥ : Ideal B) := by
        rw [← hInf, Ideal.mem_iInf]
        exact hall
      exact hy (Ideal.mem_bot.mp hybot)
    push Not at hNotAll
    let n₀ := Nat.find hNotAll
    have hn₀_not : y ∉ (IsLocalRing.maximalIdeal B) ^ n₀ := Nat.find_spec hNotAll
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', pow_zero] at hn₀_not
      exact hn₀_not (by simp)
    let n := n₀ - 1
    have hn_mem : y ∈ (IsLocalRing.maximalIdeal B) ^ n := by
      have hlt : n < n₀ := Nat.sub_lt hn₀_pos Nat.one_pos
      exact of_not_not (Nat.find_min hNotAll hlt)
    rw [hMaxB, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn_mem
    obtain ⟨u, hu⟩ := hn_mem
    have hu_unit : IsUnit u := by
      by_contra hnu
      have hu_mem : u ∈ IsLocalRing.maximalIdeal B :=
        (IsLocalRing.mem_maximalIdeal u).mpr hnu
      rw [hMaxB, Ideal.mem_span_singleton] at hu_mem
      obtain ⟨c, rfl⟩ := hu_mem
      apply hn₀_not
      rw [hMaxB, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨c, ?_⟩
      have hsucc : n + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
      rw [hu, ← hsucc, pow_succ, mul_assoc]
    exact ⟨n, hu_unit.unit, hu⟩
  have hNZD : NoZeroDivisors B := by
    constructor
    intro x y hxy
    by_contra h
    push Not at h
    obtain ⟨n, u, rfl⟩ := hFac x h.1
    obtain ⟨m, w, rfl⟩ := hFac y h.2
    have h1 : (φ ϖ₀) ^ (n + m) * ((u : B) * (w : B)) = 0 := by
      rw [pow_add]
      calc (φ ϖ₀) ^ n * (φ ϖ₀) ^ m * (↑u * ↑w)
          = ((φ ϖ₀) ^ n * ↑u) * ((φ ϖ₀) ^ m * ↑w) := by ring
        _ = 0 := hxy
    have h2 : (u : B) * (w : B) = 0 := hPow_nzd (n + m) _ h1
    have h3 : ((u * w : Bˣ) : B) ≠ 0 := Units.ne_zero (u * w)
    exact h3 (by simp at h2)
  have hDom : IsDomain B := NoZeroDivisors.to_isDomain B
  have hPIR : IsPrincipalIdealRing B := by
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · subst hI; exact ⟨0, by simp⟩
    · have hne : ∃ y ∈ I, y ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hI
        ext x
        exact ⟨fun hx => Ideal.mem_bot.mpr (hall x hx),
          fun hx => by rw [Ideal.mem_bot.mp hx]; exact I.zero_mem⟩
      have hexN : ∃ n : ℕ, ∃ u : Bˣ, (φ ϖ₀) ^ n * (u : B) ∈ I := by
        obtain ⟨y, hyI, hy0⟩ := hne
        obtain ⟨n, u, rfl⟩ := hFac y hy0
        exact ⟨n, u, hyI⟩
      let m := Nat.find hexN
      obtain ⟨u₀, hu₀⟩ := Nat.find_spec hexN
      have hπm : (φ ϖ₀) ^ m ∈ I := by
        have hmul := I.mul_mem_right ((u₀⁻¹ : Bˣ) : B) hu₀
        change (φ ϖ₀) ^ (Nat.find hexN) ∈ I
        simpa [mul_assoc] using hmul
      refine ⟨(φ ϖ₀) ^ m, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπm))⟩
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; exact Submodule.zero_mem _
      · obtain ⟨k, w, rfl⟩ := hFac z hz0
        have hmk : m ≤ k := Nat.find_min' hexN ⟨w, hz⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨(φ ϖ₀) ^ (k - m) * (w : B), ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]
  have hMaxNeBot : IsLocalRing.maximalIdeal B ≠ ⊥ := by
    intro hbot
    have hmem : φ ϖ₀ ∈ (⊥ : Ideal B) := by
      rw [← hbot, hMaxB]
      exact Ideal.subset_span rfl
    exact hϖ₀.ne_zero (hInj (by rw [map_zero]; exact Ideal.mem_bot.mp hmem))
  have hDVR : IsDiscreteValuationRing B :=
    { not_a_field' := hMaxNeBot }
  have hIrred : ∀ ϖ : A, Irreducible ϖ → Irreducible (φ ϖ) := by
    intro ϖ hϖ
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hϖ ⊢
    rw [← hMax, hϖ, Ideal.map_span, Set.image_singleton]
  have hUnit : ∀ x : nonZeroDivisors A,
      IsUnit (((algebraMap B (FractionRing B)).comp φ) x) := by
    intro x
    refine isUnit_iff_ne_zero.mpr ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr
      ((map_ne_zero_iff φ hInj).mpr (nonZeroDivisors.ne_zero x.2))
  let F : FractionRing A →+* FractionRing B :=
    IsLocalization.lift (M := nonZeroDivisors A) (S := FractionRing A) (P := FractionRing B)
      (g := (algebraMap B (FractionRing B)).comp φ) hUnit
  refine ⟨hDom, hDVR, F, IsLocalization.lift_eq hUnit, fun y => ?_⟩
  have hBase : ∀ a : A,
      Ring.ordFrac B (algebraMap B (FractionRing B) (φ a)) =
        Ring.ordFrac A (algebraMap A (FractionRing A) a) := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
      have hu1 : IsUnit (φ (u : A)) := u.isUnit.map φ
      simp only [map_mul, map_pow]
      rw [Ring.ordFrac_of_isUnit hu1, Ring.ordFrac_of_isUnit u.isUnit,
        Ring.ordFrac_irreducible (hIrred ϖ hϖ), Ring.ordFrac_irreducible hϖ]
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
  dsimp only
  have hb0 : algebraMap A (FractionRing A) (b : A) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr
      (nonZeroDivisors.ne_zero b.2)
  have hmk : IsLocalization.mk' (FractionRing A) a b =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (b : A) :=
    (eq_div_iff hb0).mpr ((mul_comm _ _).trans (IsLocalization.mk'_spec' (FractionRing A) a b))
  rw [hmk, map_div₀ F, IsLocalization.lift_eq hUnit a, IsLocalization.lift_eq hUnit (b : A),
    map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (hBase a) (hBase b)

/-- Let `p₁ : h_U₁ ⟶ S` and `p₂ : h_U₂ ⟶ S` be representable étale surjective charts of the source
`S` of a normalization datum, and `x₁ : U₁`, `x₂ : U₂` points whose stalks are domains and discrete
valuation rings. Given a scheme `V`, étale morphisms `a₁ : V ⟶ U₁`, `a₂ : V ⟶ U₂`, a point `v` with
`a₁ v = x₁` and `a₂ v = x₂`, and a morphism `r : h_V ⟶ S` with modifications `r ⟶ p₁ ∘ h(a₁)` and
`r ⟶ p₂ ∘ h(a₂)`, the composites of `Ring.ordFrac` with the chart pullbacks `ρ_{p₁,x₁}` and
`ρ_{p₂,x₂}` are equal as monoid-with-zero homomorphisms `κ(S) →*₀ ℤᵐ⁰`. -/
@[blueprint "def.stack_layer.users.dm_stacks.intrinsic_valuation_chart_refinement"]
theorem chartValuation_eq_of_commonRefinement {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W)
    (U₁ : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U₁) N.source.X)
    (hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁) (x₁ : U₁)
    [IsDomain (U₁.presheaf.stalk x₁)] [IsDiscreteValuationRing (U₁.presheaf.stalk x₁)]
    (U₂ : Scheme.{u}) (p₂ : StackInGroupoids.Hom (schemeStack U₂) N.source.X)
    (hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) p₂)
    (hSurj₂ : IsRepresentableWith (HoldsViaSome @Surjective) p₂) (x₂ : U₂)
    [IsDomain (U₂.presheaf.stalk x₂)] [IsDiscreteValuationRing (U₂.presheaf.stalk x₂)]
    (V : Scheme.{u}) (a₁ : V ⟶ U₁) (a₂ : V ⟶ U₂) (v : V)
    (r : StackInGroupoids.Hom (schemeStack V) N.source.X)
    (ha₁ : Etale a₁) (ha₂ : Etale a₂) (hv₁ : a₁ v = x₁) (hv₂ : a₂ v = x₂)
    (hr₁ : Nonempty (Pseudofunctor.StrongTrans.Modification r
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a₁)).vcomp p₁)))
    (hr₂ : Nonempty (Pseudofunctor.StrongTrans.Modification r
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a₂)).vcomp p₂))) :
    MonoidWithZeroHom.comp (Ring.ordFrac (U₁.presheaf.stalk x₁))
        (RingHom.toMonoidWithZeroHom (chartRationalPullback X W N U₁ p₁ hEt₁ hSurj₁ x₁)) =
      MonoidWithZeroHom.comp (Ring.ordFrac (U₂.presheaf.stalk x₂))
        (RingHom.toMonoidWithZeroHom (chartRationalPullback X W N U₂ p₂ hEt₂ hSurj₂ x₂)) := by
  classical
  subst hv₁
  subst hv₂
  let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  let : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  -- Step 1: Locally Noetherian for U₁ and V, hence the stalk at v is Noetherian
  have hNoethU₁ : IsLocallyNoetherian U₁ := by
    have hLFT : LocallyOfFiniteType (N.source.str ((p₁.app (.mk (op U₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U₁ ⟶ U₁)) from ⟨⟨𝟙 U₁⟩⟩))) :=
      chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U₁ p₁ hEt₁
    exact LocallyOfFiniteType.isLocallyNoetherian
      (N.source.str ((p₁.app (.mk (op U₁))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U₁ ⟶ U₁)) from ⟨⟨𝟙 U₁⟩⟩)))
  have hNoethV : IsLocallyNoetherian V := by
    let : IsLocallyNoetherian U₁ := hNoethU₁
    let : Etale a₁ := ha₁
    exact LocallyOfFiniteType.isLocallyNoetherian a₁
  have hNoethAV : IsNoetherianRing (V.presheaf.stalk v) := by
    let : IsLocallyNoetherian V := hNoethV
    obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hvW₀, -⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
    have : IsNoetherianRing Γ(V, W₀) := IsLocallyNoetherian.component_noetherian ⟨W₀, hW₀⟩
    let : Algebra Γ(V, W₀) (V.presheaf.stalk v) :=
      TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨v, hvW₀⟩
    have : IsLocalization (hW₀.primeIdealOf ⟨v, hvW₀⟩).asIdeal.primeCompl (V.presheaf.stalk v) :=
      hW₀.isLocalization_stalk ⟨v, hvW₀⟩
    exact IsLocalization.isNoetherianRing (hW₀.primeIdealOf ⟨v, hvW₀⟩).asIdeal.primeCompl
      (V.presheaf.stalk v) inferInstance
  -- Step 2: Apply dvr_ordFrac_of_flat_local to both étale stalk maps
  have hEt₁Flat : (a₁.stalkMap v).hom.Flat := by
    let : Etale a₁ := ha₁; exact Flat.stalkMap a₁ v
  have hEt₂Flat : (a₂.stalkMap v).hom.Flat := by
    let : Etale a₂ := ha₂; exact Flat.stalkMap a₂ v
  have hEt₁Max : (IsLocalRing.maximalIdeal (U₁.presheaf.stalk (a₁ v))).map (a₁.stalkMap v).hom =
      IsLocalRing.maximalIdeal (V.presheaf.stalk v) := by
    let : Etale a₁ := ha₁; exact AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale a₁ v
  have hEt₂Max : (IsLocalRing.maximalIdeal (U₂.presheaf.stalk (a₂ v))).map (a₂.stalkMap v).hom =
      IsLocalRing.maximalIdeal (V.presheaf.stalk v) := by
    let : Etale a₂ := ha₂; exact AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale a₂ v
  obtain ⟨hAV_dom, hAV_dvr, Fφ₁, hF₁, hOrd₁⟩ :=
    dvr_ordFrac_of_flat_local (a₁.stalkMap v).hom hEt₁Flat hEt₁Max
  obtain ⟨_, _, Fφ₂, hF₂, hOrd₂⟩ :=
    dvr_ordFrac_of_flat_local (a₂.stalkMap v).hom hEt₂Flat hEt₂Max
  have : IsDomain (V.presheaf.stalk v) := hAV_dom
  have : IsDiscreteValuationRing (V.presheaf.stalk v) := hAV_dvr
  -- Step 3: Compare Fφ₁ ∘ ρ₁ = Fφ₂ ∘ ρ₂ via chartRationalPullback_genericMap
  have hPullEq : Fφ₁.comp (chartRationalPullback X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v)) =
      Fφ₂.comp (chartRationalPullback X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v)) := by
    obtain ⟨ρ₁, pW₁, e₁, hDom₁, hLift₁, hCoarse₁, hρ₁⟩ :=
      chartRationalPullback_genericMap X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v)
    obtain ⟨ρ₂, pW₂, e₂, hDom₂, hLift₂, hCoarse₂, hρ₂⟩ :=
      chartRationalPullback_genericMap X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v)
    have hEq₁ : chartRationalPullback X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v) = ρ₁ :=
      (chartRationalPullback_existsUnique X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v)).unique
        (chartRationalPullback_existsUnique X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v)).choose_spec.1
        (chartRationalPullback_representedValue X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v)
          ρ₁ pW₁ e₁ hDom₁ hLift₁ hCoarse₁ hρ₁)
    have hEq₂ : chartRationalPullback X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v) = ρ₂ :=
      (chartRationalPullback_existsUnique X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v)).unique
        (chartRationalPullback_existsUnique X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v)).choose_spec.1
        (chartRationalPullback_representedValue X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v)
          ρ₂ pW₂ e₂ hDom₂ hLift₂ hCoarse₂ hρ₂)
    rw [hEq₁, hEq₂]
    let M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} := AS.1.left
    let π_S : StackInGroupoids.Hom N.sourceWhole.W.toStack (ofAlgSpace M) := AS.2.1.left
    let V_S : Scheme.{u} := AS.2.2.1
    let j_S : yoneda.obj V_S ⟶ M.obj := AS.2.2.2.1
    have hj_S : (@IsOpenImmersion).presheaf j_S := AS.2.2.2.2.2.2.2.2.2.1
    have : Mono j_S := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj_S
      intro _ _ g _
      exact inferInstance
    let algV : V.presheaf.stalk v ⟶ CommRingCat.of (FractionRing (V.presheaf.stalk v)) :=
      CommRingCat.ofHom (algebraMap (V.presheaf.stalk v) (FractionRing (V.presheaf.stalk v)))
    let alg₁ : U₁.presheaf.stalk (a₁ v) ⟶
        CommRingCat.of (FractionRing (U₁.presheaf.stalk (a₁ v))) :=
      CommRingCat.ofHom
        (algebraMap (U₁.presheaf.stalk (a₁ v)) (FractionRing (U₁.presheaf.stalk (a₁ v))))
    let alg₂ : U₂.presheaf.stalk (a₂ v) ⟶
        CommRingCat.of (FractionRing (U₂.presheaf.stalk (a₂ v))) :=
      CommRingCat.ofHom
        (algebraMap (U₂.presheaf.stalk (a₂ v)) (FractionRing (U₂.presheaf.stalk (a₂ v))))
    let fF₁ : CommRingCat.of (FractionRing (U₁.presheaf.stalk (a₁ v))) ⟶
        CommRingCat.of (FractionRing (V.presheaf.stalk v)) :=
      CommRingCat.ofHom Fφ₁
    let fF₂ : CommRingCat.of (FractionRing (U₂.presheaf.stalk (a₂ v))) ⟶
        CommRingCat.of (FractionRing (V.presheaf.stalk v)) :=
      CommRingCat.ofHom Fφ₂
    let T_V : Scheme.{u} := Spec (.of (FractionRing (V.presheaf.stalk v)))
    let η_V : T_V ⟶ V := Spec.map algV ≫ V.fromSpecStalk v
    let η₁ : Spec (.of (FractionRing (U₁.presheaf.stalk (a₁ v)))) ⟶ U₁ :=
      Spec.map alg₁ ≫ U₁.fromSpecStalk (a₁ v)
    let η₂ : Spec (.of (FractionRing (U₂.presheaf.stalk (a₂ v)))) ⟶ U₂ :=
      Spec.map alg₂ ≫ U₂.fromSpecStalk (a₂ v)
    have hη_compat₁ : Spec.map fF₁ ≫ η₁ = η_V ≫ a₁ := by
      have hcomm : alg₁ ≫ fF₁ = a₁.stalkMap v ≫ algV :=
        CommRingCat.hom_ext (RingHom.ext hF₁)
      calc Spec.map fF₁ ≫ η₁
          = (Spec.map fF₁ ≫ Spec.map alg₁) ≫ U₁.fromSpecStalk (a₁ v) := by
              simp [η₁, Category.assoc]
        _ = Spec.map (alg₁ ≫ fF₁) ≫ U₁.fromSpecStalk (a₁ v) := by
              rw [Spec.map_comp alg₁ fF₁]
        _ = Spec.map (a₁.stalkMap v ≫ algV) ≫ U₁.fromSpecStalk (a₁ v) := by
              rw [hcomm]
        _ = Spec.map algV ≫ (Spec.map (a₁.stalkMap v) ≫ U₁.fromSpecStalk (a₁ v)) := by
              rw [Spec.map_comp (a₁.stalkMap v) algV, Category.assoc]
        _ = η_V ≫ a₁ := by
              rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
              simp [η_V, Category.assoc]
    have hη_compat₂ : Spec.map fF₂ ≫ η₂ = η_V ≫ a₂ := by
      have hcomm : alg₂ ≫ fF₂ = a₂.stalkMap v ≫ algV :=
        CommRingCat.hom_ext (RingHom.ext hF₂)
      calc Spec.map fF₂ ≫ η₂
          = (Spec.map fF₂ ≫ Spec.map alg₂) ≫ U₂.fromSpecStalk (a₂ v) := by
              simp [η₂, Category.assoc]
        _ = Spec.map (alg₂ ≫ fF₂) ≫ U₂.fromSpecStalk (a₂ v) := by
              rw [Spec.map_comp alg₂ fF₂]
        _ = Spec.map (a₂.stalkMap v ≫ algV) ≫ U₂.fromSpecStalk (a₂ v) := by
              rw [hcomm]
        _ = Spec.map algV ≫ (Spec.map (a₂.stalkMap v) ≫ U₂.fromSpecStalk (a₂ v)) := by
              rw [Spec.map_comp (a₂.stalkMap v) algV, Category.assoc]
        _ = η_V ≫ a₂ := by
              rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
              simp [η_V, Category.assoc]
    -- Compare the two morphisms Spec(Frac O_{V,v}) ⟶ V_S by composing with the monomorphism j_S
    have he_eq : Spec.map fF₁ ≫ e₁ = Spec.map fF₂ ≫ e₂ := by
      apply yoneda.map_injective
      apply (cancel_mono j_S).mp
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      obtain ⟨μC₁⟩ := hCoarse₁
      obtain ⟨μC₂⟩ := hCoarse₂
      obtain ⟨μL₁⟩ := hLift₁
      obtain ⟨μL₂⟩ := hLift₂
      obtain ⟨μr₁⟩ := hr₁
      obtain ⟨μr₂⟩ := hr₂
      let w₁ : (schemeStack (Spec (.of (FractionRing (U₁.presheaf.stalk (a₁ v)))))).toSchPseudofunctor.obj ⟨op T_V⟩ :=
        ⟨⟨Spec.map fF₁⟩⟩
      let w₂ : (schemeStack (Spec (.of (FractionRing (U₂.presheaf.stalk (a₂ v)))))).toSchPseudofunctor.obj ⟨op T_V⟩ :=
        ⟨⟨Spec.map fF₂⟩⟩
      have hC1 : pt M.obj ((π_S.app ⟨op T_V⟩).toFunctor.obj
            ((pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₁ ≫ η₁⟩⟩)) =
          j_S.app (op T_V) (Spec.map fF₁ ≫ e₁) :=
        hom_eq M.obj ((μC₁.app ⟨op T_V⟩).toNatTrans.app w₁)
      have hC2 : pt M.obj ((π_S.app ⟨op T_V⟩).toFunctor.obj
            ((pW₂.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₂ ≫ η₂⟩⟩)) =
          j_S.app (op T_V) (Spec.map fF₂ ≫ e₂) :=
        hom_eq M.obj ((μC₂.app ⟨op T_V⟩).toNatTrans.app w₂)
      rw [← hC1, ← hC2]
      have hpt1 : (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₁ ≫ η₁⟩⟩ =
          (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₁⟩⟩ := by rw [hη_compat₁]
      have hpt2 : (pW₂.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₂ ≫ η₂⟩⟩ =
          (pW₂.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₂⟩⟩ := by rw [hη_compat₂]
      rw [hpt1, hpt2]
      -- Build a morphism in the full substack N.sourceWhole.W.toStack over T_V
      let obj₁ := (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₁⟩⟩
      let obj₂ := (pW₂.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₂⟩⟩
      let ιS := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
      let fL1 : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₁ ⟶ (p₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₁⟩⟩ :=
        (μL₁.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V ≫ a₁⟩⟩
      let fL2 : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₂ ⟶ (p₂.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₂⟩⟩ :=
        (μL₂.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V ≫ a₂⟩⟩
      let fr1 : (r.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V⟩⟩ ⟶ (p₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₁⟩⟩ :=
        (μr₁.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V⟩⟩
      let fr2 : (r.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V⟩⟩ ⟶ (p₂.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ a₂⟩⟩ :=
        (μr₂.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V⟩⟩
      have hIso_fr1 : IsIso fr1 := (N.source.X.isGroupoid T_V).all_isIso fr1
      have hIso_fL2 : IsIso fL2 := (N.source.X.isGroupoid T_V).all_isIso fL2
      let fS : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₁ ⟶ (ιS.app ⟨op T_V⟩).toFunctor.obj obj₂ :=
        fL1 ≫ @inv _ _ _ _ fr1 hIso_fr1 ≫ fr2 ≫ @inv _ _ _ _ fL2 hIso_fL2
      let fW : obj₁ ⟶ obj₂ := ObjectProperty.homMk fS
      exact hom_eq M.obj ((π_S.app ⟨op T_V⟩).toFunctor.map fW)
    -- Deduce Fφ₁.comp ρ₁ = Fφ₂.comp ρ₂ on the function field of V_S
    have : IsFractionRing Γ(V_S, ⊤) V_S.functionField :=
      functionField_isFractionRing_of_isAffineOpen V_S ⊤ (isAffineOpen_top V_S)
    refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(V_S, ⊤)) (RingHom.ext fun r => ?_)
    change Fφ₁ (ρ₁ (V_S.germToFunctionField ⊤ r)) = Fφ₂ (ρ₂ (V_S.germToFunctionField ⊤ r))
    rw [hρ₁ r, hρ₂ r]
    have hΓ : ∀ {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
        (e : Spec (.of R) ⟶ V_S),
        g ((Scheme.ΓSpecIso (.of R)).hom (e.appTop r)) =
          (Scheme.ΓSpecIso (.of S)).hom ((Spec.map (CommRingCat.ofHom g) ≫ e).appTop r) := by
      intro R S _ _ g e
      have hnat := congrArg (fun m => m (e.appTop r))
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)))
      rw [Scheme.Hom.comp_appTop]
      exact hnat.symm
    rw [hΓ Fφ₁ e₁, hΓ Fφ₂ e₂]
    exact congrArg (fun m : T_V ⟶ V_S => (Scheme.ΓSpecIso _).hom (m.appTop r)) he_eq
  -- Step 4: Combine
  ext f
  change Ring.ordFrac (U₁.presheaf.stalk (a₁ v))
      (chartRationalPullback X W N U₁ p₁ hEt₁ hSurj₁ (a₁ v) f) =
    Ring.ordFrac (U₂.presheaf.stalk (a₂ v))
      (chartRationalPullback X W N U₂ p₂ hEt₂ hSurj₂ (a₂ v) f)
  rw [← hOrd₁, ← hOrd₂]
  have hf := RingHom.congr_fun hPullEq f
  exact congrArg (Ring.ordFrac (V.presheaf.stalk v)) hf

end HodgeAtoms.Stack.IntegralSubstack

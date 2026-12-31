module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.Data.Int.Interval

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped WithZero TensorProduct

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

private theorem isIso_closedImmersion_of_spec_injective_factor
    {R₁ R₂ : CommRingCat.{u}} (f : R₁ ⟶ R₂) (hf : Function.Injective f)
    {Z : Scheme.{u}} (i : Z ⟶ Spec R₁) [AlgebraicGeometry.IsClosedImmersion i]
    (hfac : ∃ s : Spec R₂ ⟶ Z, s ≫ i = Spec.map f) : IsIso i := by
  rcases hfac with ⟨s, hs⟩
  have ⟨hAffZ, hSurj_i⟩ :=
    AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := i)
  have hSpec_inj : Function.Injective (Spec.map f).appTop := by
    have hnat := Scheme.ΓSpecIso_inv_naturality f
    have h1 : (Scheme.ΓSpecIso R₁).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso R₂).hom = f := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    intro a b hab
    have h2 : f ((Scheme.ΓSpecIso R₁).hom a) = f ((Scheme.ΓSpecIso R₁).hom b) := by
      rw [← h1]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      have ha : (Scheme.ΓSpecIso R₁).inv ((Scheme.ΓSpecIso R₁).hom a) = a :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso R₁).hom_inv_id a
      have hb : (Scheme.ΓSpecIso R₁).inv ((Scheme.ΓSpecIso R₁).hom b) = b :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso R₁).hom_inv_id b
      rw [ha, hb, hab]
    have h3 := hf h2
    have ha : (Scheme.ΓSpecIso R₁).inv ((Scheme.ΓSpecIso R₁).hom a) = a :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso R₁).hom_inv_id a
    have hb : (Scheme.ΓSpecIso R₁).inv ((Scheme.ΓSpecIso R₁).hom b) = b :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso R₁).hom_inv_id b
    rw [← ha, ← hb, h3]
  have hInj_i : Function.Injective i.appTop := by
    intro a b hab
    apply hSpec_inj
    rw [← hs, Scheme.Hom.comp_appTop]
    simp [hab]
  have : IsIso i.appTop :=
    (ConcreteCategory.isIso_iff_bijective i.appTop).mpr ⟨hInj_i, hSurj_i⟩
  have hnat := Scheme.toSpecΓ_naturality i
  have hi_eq : i = Z.isoSpec.hom ≫ Spec.map i.appTop ≫ (Spec R₁).isoSpec.inv := by
    rw [← cancel_mono (Spec R₁).isoSpec.hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact hnat
  rw [hi_eq]
  infer_instance

private theorem dvrCommonValuationTensorData
    {K A A' : Type u} [Field K]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing A'] [IsDomain A'] [IsDiscreteValuationRing A']
    (ρ : K →+* FractionRing A) (ρ' : K →+* FractionRing A')
    (hsub : ∀ k : K,
      (IsDiscreteValuationRing.maximalIdeal A).valuation (FractionRing A) (ρ k) ≤ 1 ↔
        (IsDiscreteValuationRing.maximalIdeal A').valuation (FractionRing A') (ρ' k) ≤ 1) :
    ∃ (T : Type u) (_ : CommRing T) (incL : A →+* T) (incR : A' →+* T)
      (T' : Type u) (_ : CommRing T') (ψ : T →+* T')
      (jL : FractionRing A →+* T') (jR : FractionRing A' →+* T')
      (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (θ : T →+* F),
      Function.Injective ψ ∧
      ψ.comp incL = jL.comp (algebraMap A (FractionRing A)) ∧
      ψ.comp incR = jR.comp (algebraMap A' (FractionRing A')) ∧
      jL.comp ρ = jR.comp ρ' ∧
      RingHom.ker (θ.comp incL) = IsLocalRing.maximalIdeal A ∧
      RingHom.ker (θ.comp incR) = IsLocalRing.maximalIdeal A' := by
  classical
  let L := FractionRing A
  let L' := FractionRing A'
  let v : Valuation K ℤᵐ⁰ :=
    ((IsDiscreteValuationRing.maximalIdeal A).valuation L).comap ρ
  let R : ValuationSubring K := v.valuationSubring
  have hR_to_A : ∀ r : R, ∃ a : A, algebraMap A L a = ρ r.1 := by
    intro r
    have hle : (IsDiscreteValuationRing.maximalIdeal A).valuation L (ρ r.1) ≤ 1 := r.2
    have hmem : ρ r.1 ∈ (algebraMap A L).range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro w
      have hw : w = IsDiscreteValuationRing.maximalIdeal A := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
      rwa [hw]
    exact hmem
  have hR_to_A' : ∀ r : R, ∃ a' : A', algebraMap A' L' a' = ρ' r.1 := by
    intro r
    have hle : (IsDiscreteValuationRing.maximalIdeal A').valuation L' (ρ' r.1) ≤ 1 :=
      (hsub r.1).mp r.2
    have hmem : ρ' r.1 ∈ (algebraMap A' L').range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro w
      have hw : w = IsDiscreteValuationRing.maximalIdeal A' := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
      rwa [hw]
    exact hmem
  let iA : R →+* A := {
    toFun := fun r => (hR_to_A r).choose
    map_one' := IsFractionRing.injective A L (by rw [(hR_to_A 1).choose_spec, map_one]; exact map_one ρ)
    map_mul' := fun r₁ r₂ => IsFractionRing.injective A L (by
      rw [(hR_to_A (r₁ * r₂)).choose_spec, map_mul, (hR_to_A r₁).choose_spec,
        (hR_to_A r₂).choose_spec]; exact map_mul ρ r₁.1 r₂.1)
    map_zero' := IsFractionRing.injective A L (by rw [(hR_to_A 0).choose_spec, map_zero]; exact map_zero ρ)
    map_add' := fun r₁ r₂ => IsFractionRing.injective A L (by
      rw [(hR_to_A (r₁ + r₂)).choose_spec, map_add, (hR_to_A r₁).choose_spec,
        (hR_to_A r₂).choose_spec]; exact map_add ρ r₁.1 r₂.1)
  }
  let iA' : R →+* A' := {
    toFun := fun r => (hR_to_A' r).choose
    map_one' := IsFractionRing.injective A' L' (by rw [(hR_to_A' 1).choose_spec, map_one]; exact map_one ρ')
    map_mul' := fun r₁ r₂ => IsFractionRing.injective A' L' (by
      rw [(hR_to_A' (r₁ * r₂)).choose_spec, map_mul, (hR_to_A' r₁).choose_spec,
        (hR_to_A' r₂).choose_spec]; exact map_mul ρ' r₁.1 r₂.1)
    map_zero' := IsFractionRing.injective A' L' (by rw [(hR_to_A' 0).choose_spec, map_zero]; exact map_zero ρ')
    map_add' := fun r₁ r₂ => IsFractionRing.injective A' L' (by
      rw [(hR_to_A' (r₁ + r₂)).choose_spec, map_add, (hR_to_A' r₁).choose_spec,
        (hR_to_A' r₂).choose_spec]; exact map_add ρ' r₁.1 r₂.1)
  }
  have hiA_spec : ∀ r : R, algebraMap A L (iA r) = ρ r.1 := fun r => (hR_to_A r).choose_spec
  have hiA'_spec : ∀ r : R, algebraMap A' L' (iA' r) = ρ' r.1 := fun r => (hR_to_A' r).choose_spec
  have hiA_local : IsLocalHom iA := ⟨fun r hr => by
    rcases hr with ⟨u, hu⟩
    have hr_ne : r.1 ≠ 0 := by
      intro h0
      have h1 : algebraMap A L (iA r) = 0 := by rw [hiA_spec, h0, map_zero]
      have h2 : IsUnit (algebraMap A L (iA r)) := by rw [← hu]; exact u.isUnit.map _
      exact h2.ne_zero h1
    have hinv_mem : r.1⁻¹ ∈ R := by
      change (IsDiscreteValuationRing.maximalIdeal A).valuation L (ρ r.1⁻¹) ≤ 1
      have hinv : ρ r.1⁻¹ = algebraMap A L u.inv := by
        rw [map_inv₀]
        apply inv_eq_of_mul_eq_one_right
        rw [← hiA_spec, ← map_mul, ← hu, u.val_inv, map_one]
      rw [hinv]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
    exact isUnit_iff_exists_inv.mpr ⟨⟨r.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hr_ne)⟩⟩
  have hiA'_local : IsLocalHom iA' := ⟨fun r hr => by
    rcases hr with ⟨u, hu⟩
    have hr_ne : r.1 ≠ 0 := by
      intro h0
      have h1 : algebraMap A' L' (iA' r) = 0 := by rw [hiA'_spec, h0, map_zero]
      have h2 : IsUnit (algebraMap A' L' (iA' r)) := by rw [← hu]; exact u.isUnit.map _
      exact h2.ne_zero h1
    have hinv_mem : r.1⁻¹ ∈ R := by
      have hinv : ρ' r.1⁻¹ = algebraMap A' L' u.inv := by
        rw [map_inv₀]
        apply inv_eq_of_mul_eq_one_right
        rw [← hiA'_spec, ← map_mul, ← hu, u.val_inv, map_one]
      have hle' : (IsDiscreteValuationRing.maximalIdeal A').valuation L' (ρ' r.1⁻¹) ≤ 1 := by
        rw [hinv]
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
      exact (hsub r.1⁻¹).mpr hle'
    exact isUnit_iff_exists_inv.mpr ⟨⟨r.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hr_ne)⟩⟩
  let : Algebra R A := iA.toAlgebra
  let : Algebra R A' := iA'.toAlgebra
  have hRL_alg : ∀ r : R, algebraMap R L r = ρ r.1 := fun r =>
    (IsScalarTower.algebraMap_apply R A L r).trans (hiA_spec r)
  have hRL'_alg : ∀ r : R, algebraMap R L' r = ρ' r.1 := fun r =>
    (IsScalarTower.algebraMap_apply R A' L' r).trans (hiA'_spec r)
  let fL : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  let fL' : A' →ₐ[R] L' := IsScalarTower.toAlgHom R A' L'
  let ψ : (A ⊗[R] A') →ₐ[R] (L ⊗[R] L') := Algebra.TensorProduct.map fL fL'
  have hFlatA' : Module.Flat R A' := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    refine ⟨fun r hr => ?_⟩
    intro a₁ a₂ ha
    change iA' r * a₁ = iA' r * a₂ at ha
    have hr0 : r ≠ 0 := hr.ne_zero
    have hiA'r : iA' r ≠ 0 := by
      intro h0
      have h1 : ρ' r.1 = 0 := by rw [← hiA'_spec, h0, map_zero]
      exact hr0 (Subtype.ext ((map_eq_zero_iff ρ' (RingHom.injective ρ')).mp h1))
    exact mul_left_cancel₀ hiA'r ha
  have hFlatL : Module.Flat R L := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    refine ⟨fun r hr => ?_⟩
    intro l₁ l₂ hl
    have hl' : ρ r.1 * l₁ = ρ r.1 * l₂ := by
      simpa only [Algebra.smul_def, hRL_alg] using hl
    have hr0 : r ≠ 0 := hr.ne_zero
    have hρr : ρ r.1 ≠ 0 := by
      intro h0
      exact hr0 (Subtype.ext ((map_eq_zero_iff ρ (RingHom.injective ρ)).mp h0))
    exact mul_left_cancel₀ hρr hl'
  have hψ_inj : Function.Injective ψ := by
    have hcomp : (ψ : (A ⊗[R] A') → (L ⊗[R] L')) =
        (LinearMap.lTensor L fL'.toLinearMap) ∘ (LinearMap.rTensor A' fL.toLinearMap) := by
      funext t
      induction t using TensorProduct.inductionOn with
      | tmul a a' => rfl
      | add x y hx hy => simp [hx, hy]
    rw [hcomp]
    have h1 : Function.Injective (LinearMap.rTensor A' fL.toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap fL.toLinearMap
        (IsFractionRing.injective A L)
    have h2 : Function.Injective (LinearMap.lTensor L fL'.toLinearMap) :=
      Module.Flat.lTensor_preserves_injective_linearMap fL'.toLinearMap
        (IsFractionRing.injective A' L')
    exact h2.comp h1
  let incL_A : A →+* (A ⊗[R] A') := Algebra.TensorProduct.includeLeftRingHom
  let incR_A' : A' →+* (A ⊗[R] A') :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom
  let incL_L : L →+* (L ⊗[R] L') := Algebra.TensorProduct.includeLeftRingHom
  let incR_L' : L' →+* (L ⊗[R] L') :=
    (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := L')).toRingHom
  have hψ_L : ψ.toRingHom.comp incL_A = incL_L.comp (algebraMap A L) := by
    ext a
    simp [ψ, incL_A, incL_L, fL]
  have hψ_R : ψ.toRingHom.comp incR_A' = incR_L'.comp (algebraMap A' L') := by
    ext a'
    simp [ψ, incR_A', incR_L', fL']
  have hρ_agree : incL_L.comp ρ = incR_L'.comp ρ' := by
    ext k
    change ρ k ⊗ₜ[R] (1 : L') = (1 : L) ⊗ₜ[R] ρ' k
    rcases R.mem_or_inv_mem k with hk | hk
    · let r : R := ⟨k, hk⟩
      have h1 : ρ k = r • (1 : L) := by
        rw [Algebra.smul_def, hRL_alg, mul_one]
      have h2 : ρ' k = r • (1 : L') := by
        rw [Algebra.smul_def, hRL'_alg, mul_one]
      rw [h1, h2, TensorProduct.smul_tmul]
    · by_cases hk0 : k = 0
      · simp [hk0]
      · let r : R := ⟨k⁻¹, hk⟩
        have h1 : r • ρ k = (1 : L) := by
          rw [Algebra.smul_def, hRL_alg, ← map_mul]
          simp [r, hk0]
        have h2 : r • ρ' k = (1 : L') := by
          rw [Algebra.smul_def, hRL'_alg, ← map_mul]
          simp [r, hk0]
        calc ρ k ⊗ₜ[R] (1 : L')
            = ρ k ⊗ₜ[R] (r • ρ' k) := by rw [h2]
          _ = (r • ρ k) ⊗ₜ[R] ρ' k := (TensorProduct.smul_tmul r (ρ k) (ρ' k)).symm
          _ = (1 : L) ⊗ₜ[R] ρ' k := by rw [h1]
  let κR := IsLocalRing.ResidueField R
  let κA := IsLocalRing.ResidueField A
  let κA' := IsLocalRing.ResidueField A'
  have : IsLocalHom (algebraMap R A) := hiA_local
  have : IsLocalHom (algebraMap R A') := hiA'_local
  have : Nontrivial (κA ⊗[κR] κA') :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain κR κA κA'
      (RingHom.injective (algebraMap κR κA)) (RingHom.injective (algebraMap κR κA'))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (κA ⊗[κR] κA')
  let : Field ((κA ⊗[κR] κA') ⧸ m) := Ideal.Quotient.field m
  let F := AlgebraicClosure ((κA ⊗[κR] κA') ⧸ m)
  let qF : (κA ⊗[κR] κA') →+* F := (algebraMap _ F).comp (Ideal.Quotient.mk m)
  let qL : κA →+* F := qF.comp Algebra.TensorProduct.includeLeftRingHom
  let qR : κA' →+* F :=
    qF.comp (Algebra.TensorProduct.includeRight (R := κR) (A := κA) (B := κA')).toRingHom
  let fA : A →+* F := qL.comp (IsLocalRing.residue A)
  let fA' : A' →+* F := qR.comp (IsLocalRing.residue A')
  have hfA_R : fA.comp iA = fA'.comp iA' := by
    ext r
    have h1 : IsLocalRing.residue A (iA r) = (IsLocalRing.residue R r) • (1 : κA) := by
      rw [Algebra.smul_def, mul_one]
      exact (IsLocalRing.ResidueField.map_residue (algebraMap R A) r).symm
    have h2 : IsLocalRing.residue A' (iA' r) = (IsLocalRing.residue R r) • (1 : κA') := by
      rw [Algebra.smul_def, mul_one]
      exact (IsLocalRing.ResidueField.map_residue (algebraMap R A') r).symm
    change qF (IsLocalRing.residue A (iA r) ⊗ₜ[κR] (1 : κA')) =
      qF ((1 : κA) ⊗ₜ[κR] IsLocalRing.residue A' (iA' r))
    rw [h1, h2, TensorProduct.smul_tmul]
  let : Algebra R F := (fA.comp iA).toAlgebra
  let fA_alg : A →ₐ[R] F := { fA with commutes' := fun _ => rfl }
  let fA'_alg : A' →ₐ[R] F := { fA' with commutes' := fun r => (RingHom.congr_fun hfA_R r).symm }
  let θ : (A ⊗[R] A') →+* F :=
    (Algebra.TensorProduct.lift fA_alg fA'_alg (fun _ _ => mul_comm _ _)).toRingHom
  have hθ_L : θ.comp incL_A = fA := by
    ext a
    exact (Algebra.TensorProduct.lift_tmul fA_alg fA'_alg (fun _ _ => mul_comm _ _) a (1 : A')).trans
      (by simp [fA_alg, fA'_alg])
  have hθ_R : θ.comp incR_A' = fA' := by
    ext a'
    exact (Algebra.TensorProduct.lift_tmul fA_alg fA'_alg (fun _ _ => mul_comm _ _) (1 : A) a').trans
      (by simp [fA_alg, fA'_alg])
  have hkerL : RingHom.ker (θ.comp incL_A) = IsLocalRing.maximalIdeal A := by
    rw [hθ_L]
    ext a
    change qL (IsLocalRing.residue A a) = 0 ↔ a ∈ IsLocalRing.maximalIdeal A
    rw [map_eq_zero_iff qL (RingHom.injective qL)]
    exact IsLocalRing.residue_eq_zero_iff a
  have hkerR : RingHom.ker (θ.comp incR_A') = IsLocalRing.maximalIdeal A' := by
    rw [hθ_R]
    ext a'
    change qR (IsLocalRing.residue A' a') = 0 ↔ a' ∈ IsLocalRing.maximalIdeal A'
    rw [map_eq_zero_iff qR (RingHom.injective qR)]
    exact IsLocalRing.residue_eq_zero_iff a'
  exact ⟨A ⊗[R] A', inferInstance, incL_A, incR_A', L ⊗[R] L', inferInstance, ψ.toRingHom,
    incL_L, incR_L', F, inferInstance, inferInstance, θ,
    hψ_inj, hψ_L, hψ_R, hρ_agree, hkerL, hkerR⟩

/-- Two points of representable étale surjective charts of a normalization source, with
DVR stalks whose pulled-back valuations define the same valuation subring of the source
function field, have the same image in the point space of the normalization source. -/
@[blueprint "normalization_chart_dvr_centers_eq"]
theorem normalizationChartDvrCenters_eq {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B) (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W)
    (U U' : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (p' : StackInGroupoids.Hom (schemeStack U') N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hEt' : IsRepresentableWith (HoldsViaSome @Etale) p')
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (hSurj' : IsRepresentableWith (HoldsViaSome @Surjective) p')
    (x : U) (x' : U')
    [IsDomain (U.presheaf.stalk x)] [IsDomain (U'.presheaf.stalk x')]
    [IsDiscreteValuationRing (U.presheaf.stalk x)]
    [IsDiscreteValuationRing (U'.presheaf.stalk x')]
    (hsub : ∀ y : substackFunctionField N.source N.sourceWhole,
      1 ≤ (Ring.ordFrac (U.presheaf.stalk x)) (chartRationalPullback X W N U p hEt hSurj x y) ↔
        1 ≤ (Ring.ordFrac (U'.presheaf.stalk x'))
          (chartRationalPullback X W N U' p' hEt' hSurj' x' y)) :
    StackPoints.ofScheme p x = StackPoints.ofScheme p' x' := by
  classical
  set AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  have hAffVS : IsAffine AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  have hNeVS : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  have hIntVS : IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let M : Over (AlgSpace.ofScheme.obj B) := AS.1
  let π_S : StackOver.Hom (N.sourceWhole.W.toStackOver N.source) (StackOver.ofAlgSpace M) := AS.2.1
  let V_S : Scheme.{u} := AS.2.2.1
  let j_S : yoneda.obj V_S ⟶ M.left.obj := AS.2.2.2.1
  let hDM := AS.2.2.2.2.1
  let hSep := AS.2.2.2.2.2.1
  let hFT := AS.2.2.2.2.2.2.1
  let hCoarse := AS.2.2.2.2.2.2.2.1
  let A := U.presheaf.stalk x
  let A' := U'.presheaf.stalk x'
  let L := FractionRing A
  let L' := FractionRing A'
  -- Step 1: Identify chartRationalPullback with the generic-point map on both charts.
  obtain ⟨ρ, pW, e, hDom, hLift, hCoarseMod, hρ⟩ :=
    chartRationalPullback_genericMap X W N U p hEt hSurj x
  obtain ⟨ρ', pW', e', hDom', hLift', hCoarseMod', hρ'⟩ :=
    chartRationalPullback_genericMap X W N U' p' hEt' hSurj' x'
  have hρ_eq : chartRationalPullback X W N U p hEt hSurj x = ρ := by
    have hrep := chartRationalPullback_representedValue X W N U p hEt hSurj x
      ρ pW e hDom hLift hCoarseMod hρ
    exact ((chartRationalPullback_existsUnique X W N U p hEt hSurj x).choose_spec.2 ρ hrep).symm
  have hρ'_eq : chartRationalPullback X W N U' p' hEt' hSurj' x' = ρ' := by
    have hrep' := chartRationalPullback_representedValue X W N U' p' hEt' hSurj' x'
      ρ' pW' e' hDom' hLift' hCoarseMod' hρ'
    exact ((chartRationalPullback_existsUnique X W N U' p' hEt' hSurj' x').choose_spec.2 ρ' hrep').symm
  have hsubρ : ∀ k,
      (IsDiscreteValuationRing.maximalIdeal A).valuation L (ρ k) ≤ 1 ↔
        (IsDiscreteValuationRing.maximalIdeal A').valuation L' (ρ' k) ≤ 1 := by
    intro k
    rw [← hρ_eq, ← hρ'_eq]
    by_cases hk : k = 0
    · simp [hk]
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    have ht1 : chartRationalPullback X W N U p hEt hSurj x k ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hk
    have ht2 : chartRationalPullback X W N U' p' hEt' hSurj' x' k ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hk
    have hpos1 : 0 < (IsDiscreteValuationRing.maximalIdeal A).valuation L
        (chartRationalPullback X W N U p hEt hSurj x k) :=
      (Valuation.pos_iff _).mpr ht1
    have hpos2 : 0 < (IsDiscreteValuationRing.maximalIdeal A').valuation L'
        (chartRationalPullback X W N U' p' hEt' hSurj' x' k) :=
      (Valuation.pos_iff _).mpr ht2
    have e1 : (IsDiscreteValuationRing.maximalIdeal A).valuation L
          (chartRationalPullback X W N U p hEt hSurj x k) ≤ 1 ↔
        1 ≤ (Ring.ordFrac A) (chartRationalPullback X W N U p hEt hSurj x k) := by
      rw [Ring.ordFrac_eq_valuation_inv]
      exact (one_le_inv₀ hpos1).symm
    have e2 : (IsDiscreteValuationRing.maximalIdeal A').valuation L'
          (chartRationalPullback X W N U' p' hEt' hSurj' x' k) ≤ 1 ↔
        1 ≤ (Ring.ordFrac A') (chartRationalPullback X W N U' p' hEt' hSurj' x' k) := by
      rw [Ring.ordFrac_eq_valuation_inv]
      exact (one_le_inv₀ hpos2).symm
    rw [e1, e2]
    exact hsub k
  -- Step 2: Obtain the tensor-product algebra data and closed geometric point F.
  obtain ⟨T, _, incL_A, incR_A', T', _, ψ, incL_L, incR_L', F, _, _, θ,
      hψ_inj, hψ_L, hψ_R, hρ_agree, hkerL, hkerR⟩ :=
    dvrCommonValuationTensorData ρ ρ' hsubρ
  -- Step 3: Two maps Spec T ⟶ M agree on Spec T', hence on Spec T by separatedness of B and M → B.
  let g : yoneda.obj (Spec A) ⟶ M.left.obj :=
    yoneda.map (U.fromSpecStalk x) ≫ homOfStrongTrans (pW.vcomp π_S.left)
  let g' : yoneda.obj (Spec A') ⟶ M.left.obj :=
    yoneda.map (U'.fromSpecStalk x') ≫ homOfStrongTrans (pW'.vcomp π_S.left)
  let α₁ : yoneda.obj (Spec (.of T)) ⟶ M.left.obj :=
    yoneda.map (Spec.map (CommRingCat.ofHom incL_A)) ≫ g
  let α₂ : yoneda.obj (Spec (.of T)) ⟶ M.left.obj :=
    yoneda.map (Spec.map (CommRingCat.ofHom incR_A')) ≫ g'
  let ι : Spec (.of T') ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom ψ)
  have hSpec_appTop : ∀ {R₁ R₂ : CommRingCat.{u}} (φ : R₁ ⟶ R₂),
      (Scheme.ΓSpecIso R₁).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso R₂).hom = φ := by
    intro R₁ R₂ φ
    have hnat := Scheme.ΓSpecIso_inv_naturality φ
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he_factor :
      e = Spec.map (CommRingCat.ofHom ρ) ≫ V_S.fromSpecStalk (genericPoint V_S) := by
    rw [← cancel_mono V_S.toSpecΓ, Scheme.toSpecΓ_naturality e, Scheme.toSpecΓ_naturality]
    congr 2
    rw [← cancel_mono (Scheme.ΓSpecIso (.of L)).hom]
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecStalk_appTop, Category.assoc,
      Category.assoc]
    have htop_id : (Spec V_S.functionField).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
      (Spec V_S.functionField).presheaf.map_id _
    rw [htop_id, Category.id_comp]
    change e.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom =
      V_S.germToFunctionField ⊤ ≫
        ((Scheme.ΓSpecIso V_S.functionField).inv ≫
          (Spec.map (CommRingCat.ofHom ρ)).appTop ≫ (Scheme.ΓSpecIso (.of L)).hom)
    rw [hSpec_appTop]
    ext r
    exact (hρ r).symm
  have he'_factor :
      e' = Spec.map (CommRingCat.ofHom ρ') ≫ V_S.fromSpecStalk (genericPoint V_S) := by
    rw [← cancel_mono V_S.toSpecΓ, Scheme.toSpecΓ_naturality e', Scheme.toSpecΓ_naturality]
    congr 2
    rw [← cancel_mono (Scheme.ΓSpecIso (.of L')).hom]
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecStalk_appTop, Category.assoc,
      Category.assoc]
    have htop_id : (Spec V_S.functionField).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
      (Spec V_S.functionField).presheaf.map_id _
    rw [htop_id, Category.id_comp]
    change e'.appTop ≫ (Scheme.ΓSpecIso (.of L')).hom =
      V_S.germToFunctionField ⊤ ≫
        ((Scheme.ΓSpecIso V_S.functionField).inv ≫
          (Spec.map (CommRingCat.ofHom ρ')).appTop ≫ (Scheme.ΓSpecIso (.of L')).hom)
    rw [hSpec_appTop]
    ext r
    exact (hρ' r).symm
  have hg_gen : yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A L))) ≫ g =
      yoneda.map e ≫ j_S := by
    rcases hCoarseMod with ⟨m⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact hom_eq M.left.obj ((m.app ⟨op (Spec (.of L))⟩).toNatTrans.app
      (show ULift.{u + 1} (Discrete (Spec (.of L) ⟶ Spec (.of L))) from ⟨⟨𝟙 _⟩⟩))
  have hg'_gen : yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A' L'))) ≫ g' =
      yoneda.map e' ≫ j_S := by
    rcases hCoarseMod' with ⟨m⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact hom_eq M.left.obj ((m.app ⟨op (Spec (.of L'))⟩).toNatTrans.app
      (show ULift.{u + 1} (Discrete (Spec (.of L') ⟶ Spec (.of L'))) from ⟨⟨𝟙 _⟩⟩))
  have hι_α : yoneda.map ι ≫ α₁ = yoneda.map ι ≫ α₂ := by
    have h1 : ι ≫ Spec.map (CommRingCat.ofHom incL_A) =
        Spec.map (CommRingCat.ofHom incL_L) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hψ_L)
    have h2 : ι ≫ Spec.map (CommRingCat.ofHom incR_A') =
        Spec.map (CommRingCat.ofHom incR_L') ≫
          Spec.map (CommRingCat.ofHom (algebraMap A' L')) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hψ_R)
    calc yoneda.map ι ≫ α₁
        = yoneda.map (ι ≫ Spec.map (CommRingCat.ofHom incL_A)) ≫ g := by
            simp [α₁, Functor.map_comp, Category.assoc]
      _ = yoneda.map (Spec.map (CommRingCat.ofHom incL_L)) ≫
            yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A L))) ≫ g := by
            rw [h1, Functor.map_comp, Category.assoc]
      _ = yoneda.map (Spec.map (CommRingCat.ofHom incL_L) ≫ e) ≫ j_S := by
            rw [hg_gen, Functor.map_comp, Category.assoc]
      _ = yoneda.map (Spec.map (CommRingCat.ofHom (incL_L.comp ρ)) ≫
            V_S.fromSpecStalk (genericPoint V_S)) ≫ j_S := by
            rw [he_factor, ← Category.assoc, ← Spec.map_comp]; rfl
      _ = yoneda.map (Spec.map (CommRingCat.ofHom (incR_L'.comp ρ')) ≫
            V_S.fromSpecStalk (genericPoint V_S)) ≫ j_S := by
            rw [hρ_agree]
      _ = yoneda.map (Spec.map (CommRingCat.ofHom incR_L') ≫ e') ≫ j_S := by
            rw [he'_factor, ← Category.assoc, ← Spec.map_comp]; rfl
      _ = yoneda.map (Spec.map (CommRingCat.ofHom incR_L')) ≫
            yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A' L'))) ≫ g' := by
            rw [Functor.map_comp, Category.assoc, ← hg'_gen]
      _ = yoneda.map (ι ≫ Spec.map (CommRingCat.ofHom incR_A')) ≫ g' := by
            rw [h2, Functor.map_comp, Category.assoc]
      _ = yoneda.map ι ≫ α₂ := by
            simp [α₂, Functor.map_comp, Category.assoc]
  have hβ_eq : α₁ ≫ M.hom.hom = α₂ ≫ M.hom.hom := by
    let α₁B : yoneda.obj (Spec (.of T)) ⟶ yoneda.obj B := α₁ ≫ M.hom.hom
    let α₂B : yoneda.obj (Spec (.of T)) ⟶ yoneda.obj B := α₂ ≫ M.hom.hom
    let β₁ : Spec (.of T) ⟶ B := yoneda.preimage α₁B
    let β₂ : Spec (.of T) ⟶ B := yoneda.preimage α₂B
    have hιβ : ι ≫ β₁ = ι ≫ β₂ := by
      apply yoneda.map_injective
      have hL : yoneda.map (ι ≫ β₁) = (yoneda.map ι ≫ α₁) ≫ M.hom.hom := by
        rw [Functor.map_comp, yoneda.map_preimage]
        exact (Category.assoc _ _ _).symm
      have hR : yoneda.map (ι ≫ β₂) = (yoneda.map ι ≫ α₂) ≫ M.hom.hom := by
        rw [Functor.map_comp, yoneda.map_preimage]
        exact (Category.assoc _ _ _).symm
      exact hL.trans ((congrArg (· ≫ M.hom.hom) hι_α).trans hR.symm)
    let pairB : Spec (.of T) ⟶ Limits.pullback (Limits.terminal.from B) (Limits.terminal.from B) :=
      Limits.pullback.lift β₁ β₂ (Subsingleton.elim _ _)
    let ΔB := Limits.pullback.diagonal (Limits.terminal.from B)
    have : AlgebraicGeometry.IsClosedImmersion ΔB := IsSeparated.isClosedImmersion_diagonal
    let iB : Limits.pullback ΔB pairB ⟶ Spec (.of T) := Limits.pullback.snd ΔB pairB
    have hLiftB : ∃ s : Spec (.of T') ⟶ Limits.pullback ΔB pairB, s ≫ iB = ι := by
      refine ⟨Limits.pullback.lift (ι ≫ β₁) ι ?_, Limits.pullback.lift_snd _ _ _⟩
      apply Limits.pullback.hom_ext
      · simp [ΔB, pairB, Category.assoc]
      · simp [ΔB, pairB, Category.assoc, hιβ]
    have : IsIso iB :=
      isIso_closedImmersion_of_spec_injective_factor (CommRingCat.ofHom ψ) hψ_inj iB hLiftB
    have hβ12 : β₁ = β₂ := by
      have hpair : pairB = inv iB ≫ (Limits.pullback.fst ΔB pairB ≫ ΔB) := by
        rw [IsIso.eq_inv_comp]
        exact (Limits.pullback.condition (f := ΔB) (g := pairB)).symm
      have h1 : β₁ = inv iB ≫ Limits.pullback.fst ΔB pairB := by
        have h := congrArg
          (· ≫ Limits.pullback.fst (Limits.terminal.from B) (Limits.terminal.from B)) hpair
        simpa [pairB, ΔB, Category.assoc] using h
      have h2 : β₂ = inv iB ≫ Limits.pullback.fst ΔB pairB := by
        have h := congrArg
          (· ≫ Limits.pullback.snd (Limits.terminal.from B) (Limits.terminal.from B)) hpair
        simpa [pairB, ΔB, Category.assoc] using h
      exact h1.trans h2.symm
    exact (yoneda.map_preimage α₁B).symm.trans ((congrArg yoneda.map hβ12).trans
      (yoneda.map_preimage α₂B))
  have hSepM : IsSeparatedHom M.hom.hom := by
    apply coarseModuliSpace_isSeparatedHom (N.sourceWhole.W.toStackOver N.source) hDM hSep hFT
      M.left π_S.left hCoarse M.hom
    have hw : π_S.left.vcomp (HodgeAtoms.Stack.ofPresheafHom M.hom.hom) =
        (N.sourceWhole.W.toStackOver N.source).toBase := π_S.w
    exact ⟨hw ▸ Pseudofunctor.StrongTrans.Modification.id
      (π_S.left.vcomp (HodgeAtoms.Stack.ofPresheafHom M.hom.hom))⟩
  have hα_eq : α₁ = α₂ := by
    have hDiag : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        (Limits.pullback.diagonal M.hom.hom) :=
      (isSeparatedHom_iff M.hom.hom).mp hSepM
    let pairM : yoneda.obj (Spec (.of T)) ⟶ Limits.pullback M.hom.hom M.hom.hom :=
      Limits.pullback.lift α₁ α₂ hβ_eq
    let iM : hDiag.rep.pullback pairM ⟶ Spec (.of T) := hDiag.rep.snd pairM
    have : AlgebraicGeometry.IsClosedImmersion iM := hDiag.property_snd pairM
    have hcomm : (yoneda.map ι ≫ α₁) ≫ Limits.pullback.diagonal M.hom.hom =
        yoneda.map ι ≫ pairM := by
      apply Limits.pullback.hom_ext
      · simp [pairM, Category.assoc]
      · simp [pairM, Category.assoc, hι_α]
    have hLiftM : ∃ s : Spec (.of T') ⟶ hDiag.rep.pullback pairM, s ≫ iM = ι :=
      ⟨hDiag.rep.lift (yoneda.map ι ≫ α₁) ι hcomm, hDiag.rep.lift_snd _ _ _⟩
    have : IsIso iM :=
      isIso_closedImmersion_of_spec_injective_factor (CommRingCat.ofHom ψ) hψ_inj iM hLiftM
    have hpair : pairM = (yoneda.map (inv iM) ≫ hDiag.rep.fst pairM) ≫
        Limits.pullback.diagonal M.hom.hom := by
      rw [Category.assoc, hDiag.rep.w pairM, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have h1 : α₁ = yoneda.map (inv iM) ≫ hDiag.rep.fst pairM := by
      have h := congrArg (· ≫ Limits.pullback.fst M.hom.hom M.hom.hom) hpair
      simpa [pairM, Category.assoc] using h
    have h2 : α₂ = yoneda.map (inv iM) ≫ hDiag.rep.fst pairM := by
      have h := congrArg (· ≫ Limits.pullback.snd M.hom.hom M.hom.hom) hpair
      simpa [pairM, Category.assoc] using h
    exact h1.trans h2.symm
  -- Step 4: Evaluate at Spec F over the closed points and apply injectivity on geometric points.
  let K_F : Scheme.{u} := Spec (.of F)
  let z₀ : K_F := (⊥ : PrimeSpectrum F)
  let s₁ : K_F ⟶ U := Spec.map (CommRingCat.ofHom (θ.comp incL_A)) ≫ U.fromSpecStalk x
  let s₂ : K_F ⟶ U' := Spec.map (CommRingCat.ofHom (θ.comp incR_A')) ≫ U'.fromSpecStalk x'
  have hs₁_pt : s₁ z₀ = x := by
    have hcp : Spec.map (CommRingCat.ofHom (θ.comp incL_A)) z₀ = IsLocalRing.closedPoint A := by
      apply PrimeSpectrum.ext
      ext a
      change (θ.comp incL_A) a ∈ (⊥ : Ideal F) ↔ a ∈ IsLocalRing.maximalIdeal A
      rw [Ideal.mem_bot, ← RingHom.mem_ker, hkerL]
    change U.fromSpecStalk x (Spec.map (CommRingCat.ofHom (θ.comp incL_A)) z₀) = x
    rw [hcp]
    exact Scheme.fromSpecStalk_closedPoint
  have hs₂_pt : s₂ z₀ = x' := by
    have hcp : Spec.map (CommRingCat.ofHom (θ.comp incR_A')) z₀ = IsLocalRing.closedPoint A' := by
      apply PrimeSpectrum.ext
      ext a'
      change (θ.comp incR_A') a' ∈ (⊥ : Ideal F) ↔ a' ∈ IsLocalRing.maximalIdeal A'
      rw [Ideal.mem_bot, ← RingHom.mem_ker, hkerR]
    change U'.fromSpecStalk x' (Spec.map (CommRingCat.ofHom (θ.comp incR_A')) z₀) = x'
    rw [hcp]
    exact Scheme.fromSpecStalk_closedPoint
  let hMap {S₁ S₂ : Scheme.{u}} (m : S₁ ⟶ S₂) :
      StackInGroupoids.Hom (schemeStack S₁) (schemeStack S₂) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map m)
  let mk {S : Scheme.{u}} (m : K_F ⟶ S) : (schemeStack S).toSchPseudofunctor.obj ⟨op K_F⟩ :=
    show ULift.{u + 1} (Discrete (K_F ⟶ S)) from ⟨⟨m⟩⟩
  let idK : (schemeStack K_F).toSchPseudofunctor.obj ⟨op K_F⟩ := mk (𝟙 K_F)
  let q₁ : StackInGroupoids.Hom (schemeStack K_F) N.sourceWhole.W.toStack :=
    (hMap s₁).vcomp pW
  let q₂ : StackInGroupoids.Hom (schemeStack K_F) N.sourceWhole.W.toStack :=
    (hMap s₂).vcomp pW'
  have hMeq :
      pt M.left.obj ((π_S.left.app ⟨op K_F⟩).toFunctor.obj ((q₁.app ⟨op K_F⟩).toFunctor.obj idK)) =
      pt M.left.obj ((π_S.left.app ⟨op K_F⟩).toFunctor.obj ((q₂.app ⟨op K_F⟩).toFunctor.obj idK)) := by
    have hθ_α : yoneda.map (Spec.map (CommRingCat.ofHom θ)) ≫ α₁ =
        yoneda.map (Spec.map (CommRingCat.ofHom θ)) ≫ α₂ := congrArg _ hα_eq
    have hs_eq : yoneda.map s₁ ≫ homOfStrongTrans (pW.vcomp π_S.left) =
        yoneda.map s₂ ≫ homOfStrongTrans (pW'.vcomp π_S.left) := by
      calc yoneda.map s₁ ≫ homOfStrongTrans (pW.vcomp π_S.left)
          = yoneda.map (Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom incL_A)) ≫ g := by
              rw [← Spec.map_comp]; simp [s₁, g, Functor.map_comp, Category.assoc]
        _ = yoneda.map (Spec.map (CommRingCat.ofHom θ)) ≫ α₁ := by
              simp [α₁, Functor.map_comp, Category.assoc]
        _ = yoneda.map (Spec.map (CommRingCat.ofHom θ)) ≫ α₂ := hθ_α
        _ = yoneda.map (Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom incR_A')) ≫ g' := by
              simp [α₂, Functor.map_comp, Category.assoc]
        _ = yoneda.map s₂ ≫ homOfStrongTrans (pW'.vcomp π_S.left) := by
              rw [← Spec.map_comp]; simp [s₂, g', Functor.map_comp, Category.assoc]
    have happ := congrArg yonedaEquiv hs_eq
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at happ
    have hid1 : ((hMap s₁).app ⟨op K_F⟩).toFunctor.obj idK = mk s₁ := by
      change ULift.up (Discrete.mk (𝟙 K_F ≫ s₁)) = ULift.up (Discrete.mk s₁)
      rw [Category.id_comp]
    have hid2 : ((hMap s₂).app ⟨op K_F⟩).toFunctor.obj idK = mk s₂ := by
      change ULift.up (Discrete.mk (𝟙 K_F ≫ s₂)) = ULift.up (Discrete.mk s₂)
      rw [Category.id_comp]
    have hobj1 : (q₁.app ⟨op K_F⟩).toFunctor.obj idK = (pW.app ⟨op K_F⟩).toFunctor.obj (mk s₁) := by
      change (pW.app ⟨op K_F⟩).toFunctor.obj (((hMap s₁).app ⟨op K_F⟩).toFunctor.obj idK) = _
      rw [hid1]
    have hobj2 : (q₂.app ⟨op K_F⟩).toFunctor.obj idK = (pW'.app ⟨op K_F⟩).toFunctor.obj (mk s₂) := by
      change (pW'.app ⟨op K_F⟩).toFunctor.obj (((hMap s₂).app ⟨op K_F⟩).toFunctor.obj idK) = _
      rw [hid2]
    rw [hobj1, hobj2]
    exact happ
  obtain ⟨isoObj⟩ := hCoarse.2.nonempty_iso_obj F hMeq
  rcases hLift with ⟨mLift⟩
  rcases hLift' with ⟨mLift'⟩
  have : IsGroupoid (N.source.X.toSchPseudofunctor.obj ⟨op K_F⟩) := hEt.2.1 K_F
  let incl := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
  have hid1 : ((hMap s₁).app ⟨op K_F⟩).toFunctor.obj idK = mk s₁ := by
    change ULift.up (Discrete.mk (𝟙 K_F ≫ s₁)) = ULift.up (Discrete.mk s₁)
    rw [Category.id_comp]
  have hid2 : ((hMap s₂).app ⟨op K_F⟩).toFunctor.obj idK = mk s₂ := by
    change ULift.up (Discrete.mk (𝟙 K_F ≫ s₂)) = ULift.up (Discrete.mk s₂)
    rw [Category.id_comp]
  let e1 : (incl.app ⟨op K_F⟩).toFunctor.obj ((pW.app ⟨op K_F⟩).toFunctor.obj (mk s₁)) ≅
      (p.app ⟨op K_F⟩).toFunctor.obj (mk s₁) :=
    @asIso _ _ _ _ ((mLift.app ⟨op K_F⟩).toNatTrans.app (mk s₁)) (IsGroupoid.all_isIso _)
  let e2 : (incl.app ⟨op K_F⟩).toFunctor.obj ((pW.app ⟨op K_F⟩).toFunctor.obj (mk s₁)) ≅
      (incl.app ⟨op K_F⟩).toFunctor.obj ((pW'.app ⟨op K_F⟩).toFunctor.obj (mk s₂)) :=
    eqToIso (by
      change (incl.app ⟨op K_F⟩).toFunctor.obj ((pW.app ⟨op K_F⟩).toFunctor.obj (mk s₁)) =
        (incl.app ⟨op K_F⟩).toFunctor.obj
          ((pW.app ⟨op K_F⟩).toFunctor.obj (((hMap s₁).app ⟨op K_F⟩).toFunctor.obj idK))
      rw [hid1]) ≪≫
    (incl.app ⟨op K_F⟩).toFunctor.mapIso isoObj ≪≫
    eqToIso (by
      change (incl.app ⟨op K_F⟩).toFunctor.obj
        ((pW'.app ⟨op K_F⟩).toFunctor.obj (((hMap s₂).app ⟨op K_F⟩).toFunctor.obj idK)) = _
      rw [hid2])
  let e3 : (incl.app ⟨op K_F⟩).toFunctor.obj ((pW'.app ⟨op K_F⟩).toFunctor.obj (mk s₂)) ≅
      (p'.app ⟨op K_F⟩).toFunctor.obj (mk s₂) :=
    @asIso _ _ _ _ ((mLift'.app ⟨op K_F⟩).toNatTrans.app (mk s₂)) (IsGroupoid.all_isIso _)
  let eS : (p.app ⟨op K_F⟩).toFunctor.obj (mk s₁) ≅ (p'.app ⟨op K_F⟩).toFunctor.obj (mk s₂) :=
    e1.symm ≪≫ e2 ≪≫ e3
  let L_F := Spec (K_F.residueField z₀)
  let tF : L_F ⟶ K_F := K_F.fromSpecResidueField z₀
  let j₁ : L_F ⟶ Spec (U.residueField x) :=
    Spec.map (s₁.residueFieldMap z₀) ≫ Spec.map (U.residueFieldCongr hs₁_pt).inv
  let j₂ : L_F ⟶ Spec (U'.residueField x') :=
    Spec.map (s₂.residueFieldMap z₀) ≫ Spec.map (U'.residueFieldCongr hs₂_pt).inv
  have hcongr : ∀ {V : Scheme.{u}} {y₁ y₂ : V} (hy : y₁ = y₂),
      Spec.map (V.residueFieldCongr hy).inv ≫ V.fromSpecResidueField y₂ =
        V.fromSpecResidueField y₁ := by
    rintro V y _ rfl
    simp
  have hj₁ : j₁ ≫ U.fromSpecResidueField x = tF ≫ s₁ := by
    change (Spec.map (s₁.residueFieldMap z₀) ≫ Spec.map (U.residueFieldCongr hs₁_pt).inv) ≫
      U.fromSpecResidueField x = tF ≫ s₁
    rw [Category.assoc, hcongr hs₁_pt]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s₁ z₀
  have hj₂ : j₂ ≫ U'.fromSpecResidueField x' = tF ≫ s₂ := by
    change (Spec.map (s₂.residueFieldMap z₀) ≫ Spec.map (U'.residueFieldCongr hs₂_pt).inv) ≫
      U'.fromSpecResidueField x' = tF ≫ s₂
    rw [Category.assoc, hcongr hs₂_pt]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s₂ z₀
  refine Quot.sound ⟨L_F,
    ⟨K_F.residueField z₀, Field.toIsField (K_F.residueField z₀), ⟨Iso.refl _⟩⟩,
    j₁, j₂, ⟨?_⟩⟩
  let idU : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ULift.up (Discrete.mk (𝟙 U))
  let idU' : (schemeStack U').toSchPseudofunctor.obj ⟨op U'⟩ := ULift.up (Discrete.mk (𝟙 U'))
  let f₁ := U.fromSpecResidueField x
  let f₂ := U'.fromSpecResidueField x'
  have h1a : (N.source.X.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj
      ((N.source.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
        ((p.app ⟨op U⟩).toFunctor.obj idU)) ≅
      (N.source.X.toSchPseudofunctor.map (j₁ ≫ f₁).op.toLoc).toFunctor.obj
        ((p.app ⟨op U⟩).toFunctor.obj idU) :=
    (Cat.Hom.toNatIso (N.source.X.toSchPseudofunctor.mapComp f₁.op.toLoc j₁.op.toLoc)).symm.app _
  have h1b : (N.source.X.toSchPseudofunctor.map (j₁ ≫ f₁).op.toLoc).toFunctor.obj
        ((p.app ⟨op U⟩).toFunctor.obj idU) ≅
      (p.app ⟨op L_F⟩).toFunctor.obj (ULift.up (Discrete.mk (tF ≫ s₁))) :=
    (Cat.Hom.toNatIso (p.naturality (j₁ ≫ f₁).op.toLoc)).symm.app idU ≪≫
      eqToIso (congrArg (p.app ⟨op L_F⟩).toFunctor.obj
        (congrArg ULift.up (congrArg Discrete.mk
          (by change (j₁ ≫ f₁) ≫ 𝟙 U = tF ≫ s₁; rw [Category.comp_id, hj₁]))))
  have h2 : (p.app ⟨op L_F⟩).toFunctor.obj (ULift.up (Discrete.mk (tF ≫ s₁))) ≅
      (N.source.X.toSchPseudofunctor.map tF.op.toLoc).toFunctor.obj
        ((p.app ⟨op K_F⟩).toFunctor.obj (mk s₁)) :=
    (Cat.Hom.toNatIso (p.naturality tF.op.toLoc)).app (mk s₁)
  have h3 : (N.source.X.toSchPseudofunctor.map tF.op.toLoc).toFunctor.obj
        ((p.app ⟨op K_F⟩).toFunctor.obj (mk s₁)) ≅
      (N.source.X.toSchPseudofunctor.map tF.op.toLoc).toFunctor.obj
        ((p'.app ⟨op K_F⟩).toFunctor.obj (mk s₂)) :=
    (N.source.X.toSchPseudofunctor.map tF.op.toLoc).toFunctor.mapIso eS
  have h4 : (N.source.X.toSchPseudofunctor.map tF.op.toLoc).toFunctor.obj
        ((p'.app ⟨op K_F⟩).toFunctor.obj (mk s₂)) ≅
      (p'.app ⟨op L_F⟩).toFunctor.obj (ULift.up (Discrete.mk (tF ≫ s₂))) :=
    (Cat.Hom.toNatIso (p'.naturality tF.op.toLoc)).symm.app (mk s₂)
  have h5a : (p'.app ⟨op L_F⟩).toFunctor.obj (ULift.up (Discrete.mk (tF ≫ s₂))) ≅
      (N.source.X.toSchPseudofunctor.map (j₂ ≫ f₂).op.toLoc).toFunctor.obj
        ((p'.app ⟨op U'⟩).toFunctor.obj idU') :=
    eqToIso (congrArg (p'.app ⟨op L_F⟩).toFunctor.obj
        (congrArg ULift.up (congrArg Discrete.mk
          (by change tF ≫ s₂ = (j₂ ≫ f₂) ≫ 𝟙 U'; rw [Category.comp_id, hj₂])))) ≪≫
      (Cat.Hom.toNatIso (p'.naturality (j₂ ≫ f₂).op.toLoc)).app idU'
  have h5b : (N.source.X.toSchPseudofunctor.map (j₂ ≫ f₂).op.toLoc).toFunctor.obj
        ((p'.app ⟨op U'⟩).toFunctor.obj idU') ≅
      (N.source.X.toSchPseudofunctor.map j₂.op.toLoc).toFunctor.obj
        ((N.source.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          ((p'.app ⟨op U'⟩).toFunctor.obj idU')) :=
    (Cat.Hom.toNatIso (N.source.X.toSchPseudofunctor.mapComp f₂.op.toLoc j₂.op.toLoc)).app _
  exact h1a ≪≫ h1b ≪≫ h2 ≪≫ h3 ≪≫ h4 ≪≫ h5a ≪≫ h5b

/-- Proportionality version of `normalizationChartDvrCenters_eq`: if nonzero powers `a` and
`b` of the pulled-back orders agree on the source function field, the two chart points have
the same image in the point space of the normalization source. -/
theorem normalizationChartDvrCenters_eq_of_pow_eq {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W)
    (U U' : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (p' : StackInGroupoids.Hom (schemeStack U') N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hEt' : IsRepresentableWith (HoldsViaSome @Etale) p')
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (hSurj' : IsRepresentableWith (HoldsViaSome @Surjective) p')
    (x : U) (x' : U')
    [IsDomain (U.presheaf.stalk x)] [IsDomain (U'.presheaf.stalk x')]
    [IsDiscreteValuationRing (U.presheaf.stalk x)]
    [IsDiscreteValuationRing (U'.presheaf.stalk x')]
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpow : ∀ y : substackFunctionField N.source N.sourceWhole,
      ((Ring.ordFrac (U.presheaf.stalk x)) (chartRationalPullback X W N U p hEt hSurj x y)) ^ a =
        ((Ring.ordFrac (U'.presheaf.stalk x'))
          (chartRationalPullback X W N U' p' hEt' hSurj' x' y)) ^ b) :
    StackPoints.ofScheme p x = StackPoints.ofScheme p' x' := by
  apply normalizationChartDvrCenters_eq X W N U U' p p' hEt hEt' hSurj hSurj' x x'
  intro y
  by_cases hy : y = 0
  · have h1 : (chartRationalPullback X W N U p hEt hSurj x) y = 0 := by
      rw [hy]
      exact map_zero _
    have h2 : (chartRationalPullback X W N U' p' hEt' hSurj' x') y = 0 := by
      rw [hy]
      exact map_zero _
    rw [h1, h2]
    simp only [map_zero, iff_self]
  calc (1 ≤ (Ring.ordFrac (U.presheaf.stalk x)) (chartRationalPullback X W N U p hEt hSurj x y))
      ↔ 1 ≤ ((Ring.ordFrac (U.presheaf.stalk x))
          (chartRationalPullback X W N U p hEt hSurj x y)) ^ a :=
        (one_le_pow_iff_of_nonneg zero_le ha).symm
    _ ↔ 1 ≤ ((Ring.ordFrac (U'.presheaf.stalk x'))
          (chartRationalPullback X W N U' p' hEt' hSurj' x' y)) ^ b :=
        iff_of_eq (congrArg (fun t => 1 ≤ t) (hpow y))
    _ ↔ 1 ≤ (Ring.ordFrac (U'.presheaf.stalk x'))
          (chartRationalPullback X W N U' p' hEt' hSurj' x' y) :=
        one_le_pow_iff_of_nonneg zero_le hb

end HodgeAtoms.Stack.IntegralSubstack

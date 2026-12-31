module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization.api
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_gluing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import StacksFrontier.AlgebraicGeometry.Constructions.ProjBasicOpen
import Mathlib.RingTheory.GradedAlgebra.Radical

public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Sections of the associated sheaf of an internally graded module over a standard open
`D₊(h)` are exactly the homogeneous fractions `m / h^k` with `m` homogeneous of degree
`k · deg h`; and a homogeneous element killed near every point of `D₊(f)` is killed by a
power of `f`. -/
@[blueprint "basic_open_section_localization"]
theorem basicOpenSectionLocalization
    {X : Type} [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X]
    (𝓧 : ℤ → Submodule ℂ X) [DirectSum.Decomposition 𝓧] [SetLike.GradedSMul 𝒜ℤ 𝓧]
    (h : R) (e : ℕ) (hh : h ∈ 𝒜 e) (he : 0 < e) :
    (∀ (s : Γ(associatedGradedModuleSheafOnProj 𝓧, Proj.basicOpen 𝒜 h)),
      ∃ (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) ∧
        ∀ (y : Proj 𝒜) (hy : y ∈ Proj.basicOpen 𝒜 h),
          s.1 ⟨y, hy⟩ = LocalizedModule.mk m
            ⟨h ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 h y).mp hy) k⟩) ∧
    (∀ (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) →
      ∃ (s : Γ(associatedGradedModuleSheafOnProj 𝓧, Proj.basicOpen 𝒜 h)),
        ∀ (y : Proj 𝒜) (hy : y ∈ Proj.basicOpen 𝒜 h),
          s.1 ⟨y, hy⟩ = LocalizedModule.mk m
            ⟨h ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 h y).mp hy) k⟩) ∧
    (∀ {w : X} {d : ℤ}, w ∈ 𝓧 d → ∀ {f : R} {m : ℕ}, f ∈ 𝒜 m → 0 < m →
      (∀ (y : Proj 𝒜), f ∉ y.asHomogeneousIdeal →
        ∃ t, t ∉ y.asHomogeneousIdeal ∧ t • w = 0) →
      ∃ N : ℕ, (f ^ N) • w = 0) ∧
    (∀ {z : LocalizedModule.Away h X},
      z ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ →
        ∃ (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) ∧
          z = LocalizedModule.mk m ⟨h ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩) := by
  classical
  have hhZ : h ∈ 𝒜ℤ (e : ℤ) := standardHomogeneous_mem_integer e h hh
  have hsingle : ∀ {z : LocalizedModule.Away h X},
      z ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, hhZ⟩ →
        ∃ (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) ∧
          z = LocalizedModule.mk m ⟨h ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ := by
    intro z hz
    rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, y, hy, _, rfl⟩ := hw
      exact ⟨r, y, hy, rfl⟩
    | zero =>
      refine ⟨0, 0, by simp, ?_⟩
      exact (LocalizedModule.zero_mk (S := Submonoid.powers h)
        (⟨h ^ 0, 0, rfl⟩ : Submonoid.powers h)).symm
    | add w₁ w₂ _ _ hw₁ hw₂ =>
      obtain ⟨r₁, y₁, hy₁, rfl⟩ := hw₁
      obtain ⟨r₂, y₂, hy₂, rfl⟩ := hw₂
      refine ⟨r₁ + r₂, h ^ r₂ • y₁ + h ^ r₁ • y₂, ?_, ?_⟩
      · have h1 : h ^ r₂ • y₁ ∈ 𝓧 ((r₁ + r₂) • (e : ℤ)) := by
          rw [add_smul, add_comm]
          exact SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded r₂ hhZ) hy₁
        have h2 : h ^ r₁ • y₂ ∈ 𝓧 ((r₁ + r₂) • (e : ℤ)) := by
          rw [add_smul]
          exact SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded r₁ hhZ) hy₂
        exact (𝓧 _).add_mem h1 h2
      · rw [LocalizedModule.mk_add_mk]
        have hmul : (⟨h ^ r₁, r₁, rfl⟩ : Submonoid.powers h) *
            ⟨h ^ r₂, r₂, rfl⟩ = ⟨h ^ (r₁ + r₂), r₁ + r₂, rfl⟩ := by
          ext; simp [pow_add]
        rw [hmul]
        rfl
    | smul a w _ hw =>
      obtain ⟨r, y, hy, rfl⟩ := hw
      obtain ⟨s, c, hc, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜ℤ hhZ a
      refine ⟨s + r, c • y, ?_, ?_⟩
      · rw [add_smul]
        exact SetLike.GradedSMul.smul_mem hc hy
      · change @SMul.smul _ _ (LocalizedModule.moduleOfIsLocalization
            (S := Submonoid.powers h) (M := X)
            (T := Localization (Submonoid.powers h))).toSMul
          (algebraMap (HomogeneousLocalization.Away 𝒜ℤ h)
            (Localization (Submonoid.powers h))
            (HomogeneousLocalization.Away.mk 𝒜ℤ hhZ s c hc))
          (LocalizedModule.mk y (⟨h ^ r, r, rfl⟩ : Submonoid.powers h)) = _
        rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
          Localization.mk_eq_mk'_apply]
        have hsmul := LocalizedModule.mk'_smul_mk (T := Localization (Submonoid.powers h))
          c y (⟨h ^ s, s, rfl⟩ : Submonoid.powers h)
          (⟨h ^ r, r, rfl⟩ : Submonoid.powers h)
        have hmul : (⟨h ^ s, s, rfl⟩ : Submonoid.powers h) *
            ⟨h ^ r, r, rfl⟩ = ⟨h ^ (s + r), s + r, rfl⟩ := by
          ext; simp [pow_add]
        rw [hmul] at hsmul
        exact hsmul
  have hgen : ∀ (a : R) (e' : ℕ) (ha : a ∈ 𝒜 e') (he' : 0 < e') (k : ℕ) (m : X),
      m ∈ 𝓧 (k • (e' : ℤ)) →
      LocalizedModule.mk m ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ ∈
        associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨(e' : ℤ), by exact_mod_cast he'⟩ ⟨a, standardHomogeneous_mem_integer e' a ha⟩ := by
    intro a e' ha he' k m hm
    rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff]
    let : Module (HomogeneousLocalization.Away 𝒜ℤ a) (LocalizedModule.Away a X) :=
      @Module.compHom (Localization (Submonoid.powers a))
        (HomogeneousLocalization.Away 𝒜ℤ a) (LocalizedModule.Away a X)
        inferInstance inferInstance
        (LocalizedModule.moduleOfIsLocalization
          (S := Submonoid.powers a) (M := X)
          (T := Localization (Submonoid.powers a)))
        inferInstance
        (algebraMap (HomogeneousLocalization.Away 𝒜ℤ a)
          (Localization (Submonoid.powers a)))
    exact Submodule.subset_span
      ⟨k, m, hm, SetLike.pow_mem_graded k (standardHomogeneous_mem_integer e' a ha), rfl⟩
  have hpow0 : ∀ {w : X} {d : ℤ}, w ∈ 𝓧 d → ∀ {f : R} {m : ℕ}, f ∈ 𝒜 m → 0 < m →
      (∀ (y : ProjectiveSpectrum.top 𝒜), f ∉ y.asHomogeneousIdeal →
        ∃ t, t ∉ y.asHomogeneousIdeal ∧ t • w = 0) →
      ∃ N : ℕ, (f ^ N) • w = 0 := by
    intro w d hw f m hf hm hypt
    set J : Ideal R := (Submodule.span R {w}).annihilator with hJdef
    have hmemJ : ∀ t : R, t ∈ J ↔ t • w = 0 := by
      intro t
      rw [hJdef, Submodule.mem_annihilator_span_singleton]
    have hJhom : J.IsHomogeneous 𝒜 := by
      intro i t ht
      rw [hmemJ] at ht ⊢
      by_cases hi : i ∈ (DirectSum.decompose 𝒜 t).support
      · have ht_eq : t • w = ∑ j ∈ (DirectSum.decompose 𝒜 t).support,
            ((DirectSum.decompose 𝒜 t j : R) • w) := by
          conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 t]
          rw [Finset.sum_smul]
        have hmemj : ∀ j : ℕ, ((DirectSum.decompose 𝒜 t j : R) • w) ∈ 𝓧 ((j : ℤ) + d) :=
          fun j => by
            have hc : (DirectSum.decompose 𝒜 t j : R) ∈ 𝒜ℤ (j : ℤ) :=
              standardHomogeneous_mem_integer j _ (SetLike.coe_mem _)
            simpa [vadd_eq_add] using SetLike.GradedSMul.smul_mem hc hw
        have h0 := congrArg (fun z : X => (DirectSum.decompose 𝓧 z ((i : ℤ) + d) : X))
          (ht_eq.symm.trans ht)
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at h0
        rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji =>
          DirectSum.decompose_of_mem_ne 𝓧 (hmemj j) (by
            intro hcontra
            apply hji
            have hcast : (j : ℤ) = (i : ℤ) := by linarith
            exact_mod_cast hcast))] at h0
        simp only [DirectSum.decompose_zero, ZeroMemClass.coe_zero] at h0
        rwa [DirectSum.decompose_of_mem_same 𝓧 (hmemj i)] at h0
      · have h0 : (DirectSum.decompose 𝒜 t i : R) = 0 := by
          have hz : DirectSum.decompose 𝒜 t i = 0 := by
            by_contra hne
            exact hi (DFinsupp.mem_support_iff.mpr hne)
          rw [hz]
          rfl
        rw [h0, zero_smul]
    suffices hfJ : f ∈ J.radical by
      obtain ⟨N, hN⟩ := hfJ
      exact ⟨N, (hmemJ _).mp hN⟩
    rw [hJhom.radical_eq]
    refine Submodule.mem_sInf.mpr fun 𝔮 h𝔮 => ?_
    obtain ⟨h𝔮hom, hJ𝔮, h𝔮prime⟩ := h𝔮
    by_contra hf𝔮
    let x : ProjectiveSpectrum.top 𝒜 :=
      { asHomogeneousIdeal := ⟨𝔮, h𝔮hom⟩
        isPrime := h𝔮prime
        not_irrelevant_le := fun hle => hf𝔮 (hle (by
          rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
            DirectSum.decompose_of_mem_ne 𝒜 hf (Nat.pos_iff_ne_zero.mp hm)])) }
    obtain ⟨t, ht, htw⟩ := hypt x hf𝔮
    exact ht (hJ𝔮 ((hmemJ t).mpr htw))
  have hinj_smul : ∀ {a : R} {T : Submonoid R} (k : ℕ),
      (∀ u : Submonoid.powers a,
        IsUnit (algebraMap R (Module.End R (LocalizedModule T X)) u)) →
      Function.Injective (fun z : LocalizedModule T X => (a ^ k) • z) := by
    intro a T k hi z1 z2 hz
    have hz : (a ^ k) • z1 = (a ^ k) • z2 := hz
    have hu := hi ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩
    have hunit_apply : ∀ z : LocalizedModule T X, hu.unit.val z = (a ^ k) • z := by
      intro z
      rw [hu.unit_spec]
      simp [Algebra.algebraMap_eq_smul_one]
    have hz' := congrArg (fun z => hu.unit⁻¹.val z) hz
    rw [← hunit_apply z1, ← hunit_apply z2] at hz'
    have e1 : hu.unit⁻¹.val (hu.unit.val z1) = z1 := by
      rw [← Module.End.mul_apply, Units.inv_mul]
      rfl
    have e2 : hu.unit⁻¹.val (hu.unit.val z2) = z2 := by
      rw [← Module.End.mul_apply, Units.inv_mul]
      rfl
    rwa [e1, e2] at hz'
  have hliftmk : ∀ {a : R} {T : Submonoid R}
      (hi : ∀ u : Submonoid.powers a,
        IsUnit (algebraMap R (Module.End R (LocalizedModule T X)) u))
      (k : ℕ) (c : R) (hc : a ^ k * c ∈ T) (x : X),
      IsLocalizedModule.lift (Submonoid.powers a)
          (LocalizedModule.mkLinearMap (Submonoid.powers a) X)
          (LocalizedModule.mkLinearMap T X) hi
          (LocalizedModule.mk x ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩)
        = LocalizedModule.mk (c • x) ⟨a ^ k * c, hc⟩ := by
    intro a T hi k c hc x
    apply hinj_smul k hi
    dsimp only
    rw [← map_smul]
    have h1 : (a ^ k) • LocalizedModule.mk x
        ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ =
        LocalizedModule.mkLinearMap (Submonoid.powers a) X x := by
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_cancel ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ x
    rw [h1, IsLocalizedModule.lift_apply, LocalizedModule.smul'_mk, smul_smul]
    exact (LocalizedModule.mk_cancel ⟨a ^ k * c, hc⟩ x).symm
  have hliftcomp : ∀ {a b : R} {T : Submonoid R}
      (hi_ab : ∀ u : Submonoid.powers a,
        IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers b) X)) u))
      (hi_ac : ∀ u : Submonoid.powers a,
        IsUnit (algebraMap R (Module.End R (LocalizedModule T X)) u))
      (hi_bc : ∀ u : Submonoid.powers b,
        IsUnit (algebraMap R (Module.End R (LocalizedModule T X)) u)),
      IsLocalizedModule.lift (Submonoid.powers a)
          (LocalizedModule.mkLinearMap (Submonoid.powers a) X)
          (LocalizedModule.mkLinearMap T X) hi_ac =
        (IsLocalizedModule.lift (Submonoid.powers b)
          (LocalizedModule.mkLinearMap (Submonoid.powers b) X)
          (LocalizedModule.mkLinearMap T X) hi_bc).comp
          (IsLocalizedModule.lift (Submonoid.powers a)
            (LocalizedModule.mkLinearMap (Submonoid.powers a) X)
            (LocalizedModule.mkLinearMap (Submonoid.powers b) X) hi_ab) := by
    intro a b T hi_ab hi_ac hi_bc
    apply IsLocalizedModule.ext (Submonoid.powers a)
      (LocalizedModule.mkLinearMap (Submonoid.powers a) X) hi_ac
    ext x
    simp only [LinearMap.comp_apply, IsLocalizedModule.lift_apply]
  have hunit_of_le : ∀ {a b : R} {na nb : ℕ}, a ∈ 𝒜 na → b ∈ 𝒜 nb → 0 < na → 0 < nb →
      Proj.basicOpen 𝒜 b ≤ Proj.basicOpen 𝒜 a →
      ∀ u : Submonoid.powers a,
        IsUnit (algebraMap R (Module.End R (LocalizedModule.Away b X)) u) := by
    intro a b na nb ha hb hna hnb hsub u
    obtain ⟨e, -, c, -, hga⟩ :=
      Stacks.ProjectiveSpectrum.exists_pow_eq_mul_of_basicOpen_le 𝒜 ha hna hb hnb hsub
    have hpow : IsUnit (algebraMap R (Module.End R (LocalizedModule.Away b X)) (b ^ e)) := by
      rw [map_pow]
      exact (IsLocalizedModule.map_units
        (LocalizedModule.mkLinearMap (Submonoid.powers b) X)
        ⟨b, Submonoid.mem_powers b⟩).pow e
    rw [hga, map_mul] at hpow
    have h1 : IsUnit (algebraMap R (Module.End R (LocalizedModule.Away b X)) a) :=
      ((Commute.map (Commute.all c a)
        (algebraMap R (Module.End R (LocalizedModule.Away b X)))).isUnit_mul_iff.mp hpow).2
    obtain ⟨_, k, rfl⟩ := u
    rw [map_pow]
    exact h1.pow k
  refine ⟨?_, ?_, hpow0, hsingle⟩
  · intro s
    have hloc : ∀ y0 : Proj.basicOpen 𝒜 h, ∃ (d : ℕ) (b : X) (t u : R) (m : ℕ),
        b ∈ 𝓧 (d : ℤ) ∧ t ∈ 𝒜 d ∧ u ∈ 𝒜 m ∧ 0 < m ∧
        y0.1 ∈ Proj.basicOpen 𝒜 u ∧
        (∀ (y : ↥(AlgebraicGeometry.Proj 𝒜)), y ∈ Proj.basicOpen 𝒜 u → t ∉ y.asHomogeneousIdeal) ∧
        (∀ (y : ↥(AlgebraicGeometry.Proj 𝒜)) (hy : y ∈ Proj.basicOpen 𝒜 h) (hyu : y ∈ Proj.basicOpen 𝒜 u),
          ∃ ht : t ∉ y.asHomogeneousIdeal, s.1 ⟨y, hy⟩ = LocalizedModule.mk b ⟨t, ht⟩) := by
      intro y0
      obtain ⟨V, hxV, iVU, hlocal⟩ := s.2 y0
      obtain ⟨d, b, t, hb, ht, hnot, heq⟩ := hlocal
      obtain ⟨m, hmpos, u, hu, hyu, huV⟩ :=
        Proj.exists_homogeneous_basicOpen_superset_le (s := {y0.1})
          (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hxV)
      refine ⟨d, b, t, u, m, hb, ht, hu, hmpos, hyu (Set.mem_singleton y0.1), ?_, ?_⟩
      · intro y hy
        exact hnot ⟨y, huV hy⟩
      · intro y hy hyu
        exact ⟨hnot ⟨y, huV hyu⟩, heq ⟨y, huV hyu⟩⟩
    choose d b t u m hb ht hu hmpos hyu hnot heq using hloc
    have hgfun : ∀ i : Proj.basicOpen 𝒜 h, h * t i * u i ∈ 𝒜 (e + d i + m i) :=
      fun i => SetLike.mul_mem_graded (SetLike.mul_mem_graded hh (ht i)) (hu i)
    have hposfun : ∀ i : Proj.basicOpen 𝒜 h, 0 < e + d i + m i :=
      fun i => by omega
    have hsub : ∀ i : Proj.basicOpen 𝒜 h,
        Proj.basicOpen 𝒜 (h * t i * u i) ≤ Proj.basicOpen 𝒜 h := by
      intro i y hy
      rw [Proj.mem_basicOpen] at hy ⊢
      intro hinh
      exact hy (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_right _ _ hinh))
    have hfac : ∀ (y : ↥(AlgebraicGeometry.Proj 𝒜)) {a b' : R}, a * b' ∉ y.asHomogeneousIdeal →
        a ∉ y.asHomogeneousIdeal ∧ b' ∉ y.asHomogeneousIdeal := by
      intro y a b' hab
      constructor
      · intro ha
        exact hab (Ideal.mul_mem_right _ _ ha)
      · intro hb'
        exact hab (Ideal.mul_mem_left _ _ hb')
    have hcov : Proj.basicOpen 𝒜 h ≤
        ⨆ i : Proj.basicOpen 𝒜 h, Proj.basicOpen 𝒜 (h * t i * u i) := by
      intro y hy
      rw [TopologicalSpace.Opens.mem_iSup]
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [Proj.mem_basicOpen]
      have hh' : h ∉ y.asHomogeneousIdeal := (Proj.mem_basicOpen 𝒜 h y).mp hy
      have hu' : u ⟨y, hy⟩ ∉ y.asHomogeneousIdeal :=
        (Proj.mem_basicOpen 𝒜 (u ⟨y, hy⟩) y).mp (hyu ⟨y, hy⟩)
      have ht' : t ⟨y, hy⟩ ∉ y.asHomogeneousIdeal :=
        hnot ⟨y, hy⟩ y (hyu ⟨y, hy⟩)
      have hprod : h * t ⟨y, hy⟩ ∉ y.asHomogeneousIdeal :=
        fun hmem => hh' ((y.isPrime.mem_or_mem hmem).resolve_right ht')
      exact fun hmem => hprod ((y.isPrime.mem_or_mem hmem).resolve_right hu')
    set hsfun : ∀ i : Proj.basicOpen 𝒜 h,
        ↥(associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨((e + d i + m i : ℕ) : ℤ), by exact_mod_cast hposfun i⟩
          ⟨h * t i * u i, standardHomogeneous_mem_integer _ _ (hgfun i)⟩) :=
      fun i => ⟨LocalizedModule.mk ((h * u i) • b i)
        ⟨(h * t i * u i) ^ 1, (Submonoid.mem_powers_iff _ _).2 ⟨1, rfl⟩⟩,
        hgen (h * t i * u i) (e + d i + m i) (hgfun i) (hposfun i) 1 _ (by
          have hmem : (h * u i) • b i ∈ 𝓧 (((e : ℤ) + (m i : ℤ)) + (d i : ℤ)) := by
            have hhu : h * u i ∈ 𝒜ℤ ((e : ℤ) + (m i : ℤ)) :=
              SetLike.mul_mem_graded hhZ (standardHomogeneous_mem_integer _ _ (hu i))
            simpa [vadd_eq_add] using SetLike.GradedSMul.smul_mem hhu (hb i)
          simpa [show ((e + d i + m i : ℕ) : ℤ) = (e : ℤ) + (m i : ℤ) + (d i : ℤ) by
            push_cast; ring] using hmem)⟩ with hsfun_def
    have hcompat : ∀ (i j : Proj.basicOpen 𝒜 h)
        (hi : ∀ u' : Submonoid.powers (h * t i * u i),
          IsUnit (algebraMap R
            (Module.End R (LocalizedModule.Away (h * t i * u i * (h * t j * u j)) X)) u'))
        (hj : ∀ u' : Submonoid.powers (h * t j * u j),
          IsUnit (algebraMap R
            (Module.End R (LocalizedModule.Away (h * t i * u i * (h * t j * u j)) X)) u')),
        IsLocalizedModule.lift (Submonoid.powers (h * t i * u i))
            (LocalizedModule.mkLinearMap (Submonoid.powers (h * t i * u i)) X)
            (LocalizedModule.mkLinearMap
              (Submonoid.powers (h * t i * u i * (h * t j * u j))) X) hi
            (hsfun i : LocalizedModule.Away (h * t i * u i) X) =
          IsLocalizedModule.lift (Submonoid.powers (h * t j * u j))
            (LocalizedModule.mkLinearMap (Submonoid.powers (h * t j * u j)) X)
            (LocalizedModule.mkLinearMap
              (Submonoid.powers (h * t i * u i * (h * t j * u j))) X) hj
            (hsfun j : LocalizedModule.Away (h * t j * u j) X) := by
      intro i j hi hj
      dsimp only [hsfun_def]
      rw [hliftmk hi 1 (h * t j * u j)
        ((Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, pow_one]⟩),
        hliftmk hj 1 (h * t i * u i)
        ((Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, pow_one, mul_comm]⟩)]
      have hw_mem : t j • b i - t i • b j ∈ 𝓧 (((d j + d i : ℕ)) : ℤ) := by
        have h1 : t j • b i ∈ 𝓧 ((d j : ℤ) + (d i : ℤ)) := by
          simpa [vadd_eq_add] using SetLike.GradedSMul.smul_mem
            (standardHomogeneous_mem_integer _ _ (ht j)) (hb i)
        have h2 : t i • b j ∈ 𝓧 ((d j : ℤ) + (d i : ℤ)) := by
          rw [add_comm]
          simpa [vadd_eq_add] using SetLike.GradedSMul.smul_mem
            (standardHomogeneous_mem_integer _ _ (ht i)) (hb j)
        have h3 := (𝓧 _).sub_mem h1 h2
        simpa using h3
      obtain ⟨N, hN⟩ := hpow0 hw_mem
        (show (h * t i * u i) * (h * t j * u j) ∈ 𝒜 ((e + d i + m i) + (e + d j + m j)) from
          SetLike.mul_mem_graded (hgfun i) (hgfun j))
        (by have := hmpos i; have := hmpos j; omega) (fun y hyf => by
          have hgi : h * t i * u i ∉ y.asHomogeneousIdeal :=
            (hfac y hyf).1
          have hgj : h * t j * u j ∉ y.asHomogeneousIdeal :=
            (hfac y hyf).2
          have hh' : h ∉ y.asHomogeneousIdeal := (hfac y (hfac y hgi).1).1
          have hyh : y ∈ Proj.basicOpen 𝒜 h := (Proj.mem_basicOpen 𝒜 h y).mpr hh'
          have hui : y ∈ Proj.basicOpen 𝒜 (u i) :=
            (Proj.mem_basicOpen 𝒜 (u i) y).mpr (hfac y hgi).2
          have huj : y ∈ Proj.basicOpen 𝒜 (u j) :=
            (Proj.mem_basicOpen 𝒜 (u j) y).mpr (hfac y hgj).2
          obtain ⟨hti, hei⟩ := heq i y hyh hui
          obtain ⟨htj, hej⟩ := heq j y hyh huj
          have hmk := hei.symm.trans hej
          rw [LocalizedModule.mk_eq] at hmk
          obtain ⟨⟨v, hv⟩, hveq⟩ := hmk
          refine ⟨v, hv, ?_⟩
          simp only [Submonoid.smul_def, smul_smul] at hveq
          rw [smul_sub, smul_smul, smul_smul, hveq, sub_self])
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨((h * t i * u i) * (h * t j * u j)) ^ N,
        (Submonoid.mem_powers_iff _ _).2 ⟨N, rfl⟩⟩, ?_⟩
      simp only [Submonoid.smul_def, pow_one, smul_smul]
      have key : ((h * t i * u i) * (h * t j * u j) * h * h * u i * u j *
            ((h * t i * u i) * (h * t j * u j)) ^ N) • (t j • b i) =
          ((h * t i * u i) * (h * t j * u j) * h * h * u i * u j *
            ((h * t i * u i) * (h * t j * u j)) ^ N) • (t i • b j) := by
        have h1 : ((h * t i * u i) * (h * t j * u j) * h * h * u i * u j *
              ((h * t i * u i) * (h * t j * u j)) ^ N) •
            (t j • b i - t i • b j) = 0 := by
          rw [← smul_smul, hN, smul_zero]
        rwa [smul_sub, sub_eq_zero] at h1
      simp only [smul_smul] at key
      have e1 : ((h * t i * u i) * (h * t j * u j)) ^ N *
            (((h * t j * u j) * (h * t i * u i)) * ((h * t j * u j) * (h * u i))) =
          ((h * t i * u i) * (h * t j * u j) * h * h * u i * u j *
            ((h * t i * u i) * (h * t j * u j)) ^ N) * t j := by
        ring
      have e2 : ((h * t i * u i) * (h * t j * u j)) ^ N *
            (((h * t i * u i) * (h * t j * u j)) * ((h * t i * u i) * (h * u j))) =
          ((h * t i * u i) * (h * t j * u j) * h * h * u i * u j *
            ((h * t i * u i) * (h * t j * u j)) ^ N) * t i := by
        ring
      rw [e1, e2]
      exact key
    obtain ⟨t0, ht0, -⟩ := associatedGradedModuleSheafOnProjStandardOpenGluing 𝓧 h e hh he
      (fun i => h * t i * u i) (fun i => e + d i + m i) hgfun hposfun hsub hcov hsfun hcompat
    obtain ⟨k, m0, hm0, ht_eq⟩ := hsingle t0.2
    refine ⟨k, m0, hm0, fun y hy => ?_⟩
    have hi_hp : ∀ u' : Submonoid.powers h,
        IsUnit (algebraMap R
          (Module.End R
            (LocalizedModule (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal
              y.isPrime) X)) u') := by
      intro u'
      obtain ⟨_, kk, rfl⟩ := u'
      exact IsLocalizedModule.map_units
        (S := @Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)
        (LocalizedModule.mkLinearMap
          (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime) X)
        ⟨h ^ kk, pow_mem ((Proj.mem_basicOpen 𝒜 h y).mp hy) kk⟩
    have hui : y ∈ Proj.basicOpen 𝒜 (u ⟨y, hy⟩) := hyu ⟨y, hy⟩
    have hgi : h * t ⟨y, hy⟩ * u ⟨y, hy⟩ ∉ y.asHomogeneousIdeal := by
      have hh' : h ∉ y.asHomogeneousIdeal := (Proj.mem_basicOpen 𝒜 h y).mp hy
      have hu' : u ⟨y, hy⟩ ∉ y.asHomogeneousIdeal :=
        (Proj.mem_basicOpen 𝒜 (u ⟨y, hy⟩) y).mp hui
      have ht' : t ⟨y, hy⟩ ∉ y.asHomogeneousIdeal := hnot ⟨y, hy⟩ y hui
      have hprod : h * t ⟨y, hy⟩ ∉ y.asHomogeneousIdeal :=
        fun hmem => hh' ((y.isPrime.mem_or_mem hmem).resolve_right ht')
      exact fun hmem => hprod ((y.isPrime.mem_or_mem hmem).resolve_right hu')
    have hi_gp : ∀ u' : Submonoid.powers (h * t ⟨y, hy⟩ * u ⟨y, hy⟩),
        IsUnit (algebraMap R
          (Module.End R
            (LocalizedModule (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal
              y.isPrime) X)) u') := by
      intro u'
      obtain ⟨_, kk, rfl⟩ := u'
      exact IsLocalizedModule.map_units
        (S := @Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)
        (LocalizedModule.mkLinearMap
          (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime) X)
        ⟨(h * t ⟨y, hy⟩ * u ⟨y, hy⟩) ^ kk, pow_mem hgi kk⟩
    have hpoint : s.1 ⟨y, hy⟩ =
        IsLocalizedModule.lift (Submonoid.powers h)
          (LocalizedModule.mkLinearMap (Submonoid.powers h) X)
          (LocalizedModule.mkLinearMap
            (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime) X) hi_hp
          (t0 : LocalizedModule.Away h X) := by
      have step : IsLocalizedModule.lift (Submonoid.powers h)
            (LocalizedModule.mkLinearMap (Submonoid.powers h) X)
            (LocalizedModule.mkLinearMap
              (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime) X) hi_hp
            (t0 : LocalizedModule.Away h X) =
          IsLocalizedModule.lift (Submonoid.powers (h * t ⟨y, hy⟩ * u ⟨y, hy⟩))
            (LocalizedModule.mkLinearMap (Submonoid.powers (h * t ⟨y, hy⟩ * u ⟨y, hy⟩)) X)
            (LocalizedModule.mkLinearMap
              (@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime) X) hi_gp
            (hsfun ⟨y, hy⟩ : LocalizedModule.Away (h * t ⟨y, hy⟩ * u ⟨y, hy⟩) X) := by
        have hcomp_eq := hliftcomp
          (hunit_of_le hh (hgfun ⟨y, hy⟩) he (hposfun ⟨y, hy⟩) (hsub ⟨y, hy⟩))
          hi_hp hi_gp
        have := LinearMap.congr_fun hcomp_eq (t0 : LocalizedModule.Away h X)
        simp only [LinearMap.comp_apply] at this
        rw [ht0 ⟨y, hy⟩ (hunit_of_le hh (hgfun ⟨y, hy⟩) he (hposfun ⟨y, hy⟩)
          (hsub ⟨y, hy⟩))] at this
        exact this
      rw [step]
      obtain ⟨hti, hei⟩ := heq ⟨y, hy⟩ y hy hui
      rw [hei]
      dsimp only [hsfun_def]
      rw [hliftmk hi_gp 1 1
        (by rw [pow_one, mul_one]; exact hgi)]
      simp only [pow_one, one_smul, mul_one]
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨t ⟨y, hy⟩, hnot ⟨y, hy⟩ y hui⟩, ?_⟩
      simp only [Submonoid.smul_def, smul_smul]
      congr 1
      show t ⟨y, hy⟩ * (h * t ⟨y, hy⟩ * u ⟨y, hy⟩) =
        t ⟨y, hy⟩ * (t ⟨y, hy⟩ * (h * u ⟨y, hy⟩))
      ring
    rw [hpoint, ht_eq]
    rw [hliftmk hi_hp k 1
      (by rw [mul_one]; exact pow_mem ((Proj.mem_basicOpen 𝒜 h y).mp hy) k)]
    simp
  · intro k m hm
    refine ⟨⟨fun y => LocalizedModule.mk m
      ⟨h ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 h y.1).mp y.2) k⟩, ?_⟩, fun y hy => rfl⟩
    intro y0
    refine ⟨Proj.basicOpen 𝒜 h, y0.2, 𝟙 _, ⟨k * e, m, h ^ k, ?_, ?_, ?_, fun y => rfl⟩⟩
    · simpa [nsmul_eq_mul] using hm
    · simpa [smul_eq_mul] using SetLike.pow_mem_graded k hh
    · intro y hyk
      exact (Proj.mem_basicOpen 𝒜 h y.1).mp y.2
        (y.1.isPrime.mem_of_pow_mem k hyk)

end HodgeAtoms

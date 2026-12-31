module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Module
import StacksFrontier.AlgebraicGeometry.Constructions.ProjBasicOpen
import StacksFrontier.RingTheory.Module.Localization.Exactness

public section

open AlgebraicGeometry
namespace HodgeAtoms

/-- Ordinary module localizations glue over a cover by positive-degree standard opens. -/
@[blueprint "proj_ungraded_localization_gluing"]
theorem projUngradedLocalizationGluing
    {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {M : Type*} [AddCommGroup M] [Module R M]
    (h : R) (n : ℕ) (hh : h ∈ 𝒜 n) (hn : 0 < n)
    {ι : Type*} (g : ι → R) (m : ι → ℕ)
    (hg : ∀ i, g i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
    (hsub : ∀ i, Proj.basicOpen 𝒜 (g i) ≤ Proj.basicOpen 𝒜 h)
    (hcov : Proj.basicOpen 𝒜 h ≤ ⨆ i, Proj.basicOpen 𝒜 (g i))
    (s : ∀ i, LocalizedModule.Away (g i) M)
    (hcompat : ∀ i j
      (hi : ∀ u : Submonoid.powers (g i), IsUnit (algebraMap R
        (Module.End R (LocalizedModule.Away (g i * g j) M)) u))
      (hj : ∀ u : Submonoid.powers (g j), IsUnit (algebraMap R
        (Module.End R (LocalizedModule.Away (g i * g j) M)) u)),
      IsLocalizedModule.lift (Submonoid.powers (g i))
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M)
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M) hi
          (s i : LocalizedModule.Away (g i) M) =
        IsLocalizedModule.lift (Submonoid.powers (g j))
          (LocalizedModule.mkLinearMap (Submonoid.powers (g j)) M)
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M) hj
          (s j : LocalizedModule.Away (g j) M)) :
    ∃! t : LocalizedModule.Away h M,
      ∀ i (hi : ∀ u : Submonoid.powers h, IsUnit (algebraMap R
          (Module.End R (LocalizedModule.Away (g i) M)) u)),
        IsLocalizedModule.lift (Submonoid.powers h)
            (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
            (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) hi
            (t : LocalizedModule.Away h M) =
          (s i : LocalizedModule.Away (g i) M) := by
  classical
  -- Step 1: Algebraic consequences of `hsub` and `hcov`.
  have hsub_pow : ∀ i, ∃ e : ℕ, ∃ a : R, g i ^ e = a * h := fun i => by
    obtain ⟨e, -, a, -, hga⟩ :=
      Stacks.ProjectiveSpectrum.exists_pow_eq_mul_of_basicOpen_le 𝒜 hh hn (hg i) (hm i) (hsub i)
    exact ⟨e, a, hga⟩
  have hcov_rad : h ∈ (Ideal.span (Set.range g)).radical := by
    let I : Ideal R := Ideal.span (Set.range g)
    have hI : I.IsHomogeneous 𝒜 := by
      apply Ideal.homogeneous_span
      rintro x ⟨i, rfl⟩
      exact ⟨m i, hg i⟩
    rw [hI.radical_eq, Ideal.mem_sInf]
    rintro J ⟨hJhom, hIJ, hJprime⟩
    by_contra hhJ
    by_cases hirr : HomogeneousIdeal.irrelevant 𝒜 ≤ (⟨J, hJhom⟩ : HomogeneousIdeal 𝒜)
    · exact hhJ (hirr (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := 𝒜) hn hh))
    · let x : ProjectiveSpectrum 𝒜 := ⟨⟨J, hJhom⟩, hJprime, hirr⟩
      have hxh : x ∈ Proj.basicOpen 𝒜 h := hhJ
      obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hxh)
      have hgi : g i ∉ J := (ProjectiveSpectrum.mem_basicOpen 𝒜 (g i) x).mp hxi
      exact hgi (hIJ (Ideal.subset_span ⟨i, rfl⟩))
  -- Step 2: Span of `g i` in `Localization.Away h` is `⊤`.
  let Rh := Localization.Away h
  have hspan_Rh : Ideal.span (Set.range fun i => algebraMap R Rh (g i)) = ⊤ := by
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hcov_rad
    rw [Ideal.eq_top_iff_one]
    have hmem : algebraMap R Rh (h ^ k) ∈ Ideal.span (Set.range fun i => algebraMap R Rh (g i)) := by
      have hmap : Ideal.map (algebraMap R Rh) (Ideal.span (Set.range g)) =
          Ideal.span (Set.range fun i => algebraMap R Rh (g i)) := by
        rw [Ideal.map_span, ← Set.range_comp]
        rfl
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hk
    have hu : IsUnit (algebraMap R Rh (h ^ k)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Rh) h).pow k
    exact Ideal.eq_top_of_isUnit_mem _ hmem hu |>.symm ▸ Submodule.mem_top
  -- Step 3: Invertibility of `h` on `LocalizedModule.Away (g i) M` and `Away (g i * g j) M`.
  have h_unit_of_pow : ∀ {N : Type _} [AddCommGroup N] [Module R N] {a : R}
      (ha : IsUnit (algebraMap R (Module.End R N) a)) (e : ℕ) (c : R) (heq : a ^ e = c * h),
      IsUnit (algebraMap R (Module.End R N) h) := by
    intro N _ _ a ha e c heq
    have hpow : IsUnit (algebraMap R (Module.End R N) (a ^ e)) := by
      rw [map_pow]
      exact ha.pow e
    rw [heq, map_mul] at hpow
    exact ((Commute.map (Commute.all c h) (algebraMap R (Module.End R N))).isUnit_mul_iff.mp hpow).2
  have hh_unit_gi : ∀ i, ∀ u : Submonoid.powers h,
      IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i) M)) u) := by
    rintro i ⟨_, k, rfl⟩
    obtain ⟨e, c, heq⟩ := hsub_pow i
    have hgi : IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i) M)) (g i)) :=
      IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M)
        ⟨g i, Submonoid.mem_powers (g i)⟩
    rw [map_pow]
    exact (h_unit_of_pow hgi e c heq).pow k
  have hgi_unit_gigj : ∀ i j, ∀ u : Submonoid.powers (g i),
      IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)) u) := by
    rintro i j ⟨_, k, rfl⟩
    have hprod : IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)) (g i * g j)) :=
      IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M)
        ⟨g i * g j, Submonoid.mem_powers (g i * g j)⟩
    rw [map_mul] at hprod
    rw [map_pow]
    exact (((Commute.map (Commute.all (g i) (g j))
      (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)))).isUnit_mul_iff.mp hprod).1).pow k
  have hgj_unit_gigj : ∀ i j, ∀ u : Submonoid.powers (g j),
      IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)) u) := by
    rintro i j ⟨_, k, rfl⟩
    have hprod : IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)) (g i * g j)) :=
      IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M)
        ⟨g i * g j, Submonoid.mem_powers (g i * g j)⟩
    rw [map_mul] at hprod
    rw [map_pow]
    exact (((Commute.map (Commute.all (g i) (g j))
      (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)))).isUnit_mul_iff.mp hprod).2).pow k
  have hh_unit_gigj : ∀ i j,
      IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i * g j) M)) h) := by
    intro i j
    obtain ⟨e, c, heq⟩ := hsub_pow i
    exact h_unit_of_pow (hgi_unit_gigj i j ⟨g i, Submonoid.mem_powers (g i)⟩) e c heq
  -- Step 4: Equip `LocalizedModule.Away (g i) M` and `LocalizedModule.Away (g i * g j) M`
  -- with `Rh`-module structures via `Rh →+* Localization.Away _` and extend scalars.
  have hh_ring_gi : ∀ i, IsUnit (algebraMap R (Localization.Away (g i)) h) := fun i =>
    Stacks.ProjectiveSpectrum.isUnit_algebraMap_away_of_basicOpen_le 𝒜 hh hn (hg i) (hm i) (hsub i)
  have hh_ring_gigj : ∀ i j, IsUnit (algebraMap R (Localization.Away (g i * g j)) h) := by
    intro i j
    obtain ⟨e, c, heq⟩ := hsub_pow i
    have hprod : IsUnit (algebraMap R (Localization.Away (g i * g j)) (g i * g j)) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g i * g j)) (g i * g j)
    rw [map_mul] at hprod
    have hgi : IsUnit (algebraMap R (Localization.Away (g i * g j)) (g i)) :=
      isUnit_of_mul_isUnit_left hprod
    have hpow : IsUnit (algebraMap R (Localization.Away (g i * g j)) (g i ^ e)) := by
      rw [map_pow]
      exact hgi.pow e
    rw [heq, map_mul] at hpow
    exact isUnit_of_mul_isUnit_right hpow
  let φGi : ∀ i, Rh →+* Localization.Away (g i) := fun i =>
    IsLocalization.Away.lift (x := h) (S := Rh) (hh_ring_gi i)
  let φGiGj : ∀ i j, Rh →+* Localization.Away (g i * g j) := fun i j =>
    IsLocalization.Away.lift (x := h) (S := Rh) (hh_ring_gigj i j)
  let modGi : ∀ i, Module Rh (LocalizedModule.Away (g i) M) :=
    fun i => Module.compHom (LocalizedModule.Away (g i) M) (φGi i)
  have towerGi : ∀ i, IsScalarTower R Rh (LocalizedModule.Away (g i) M) := fun i =>
    IsScalarTower.of_algebraMap_smul fun r x => by
      change (φGi i (algebraMap R Rh r)) • x = r • x
      rw [IsLocalization.Away.lift_eq, algebraMap_smul]
  let modGiGj : ∀ i j, Module Rh (LocalizedModule.Away (g i * g j) M) :=
    fun i j => Module.compHom (LocalizedModule.Away (g i * g j) M) (φGiGj i j)
  have towerGiGj : ∀ i j, IsScalarTower R Rh (LocalizedModule.Away (g i * g j) M) := fun i j =>
    IsScalarTower.of_algebraMap_smul fun r x => by
      change (φGiGj i j (algebraMap R Rh r)) • x = r • x
      rw [IsLocalization.Away.lift_eq, algebraMap_smul]
  let resR : ∀ i, LocalizedModule.Away h M →ₗ[R] LocalizedModule.Away (g i) M := fun i =>
    IsLocalizedModule.lift (Submonoid.powers h)
      (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
      (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) (hh_unit_gi i)
  let lR : ∀ i j, LocalizedModule.Away (g i) M →ₗ[R] LocalizedModule.Away (g i * g j) M :=
    fun i j =>
      IsLocalizedModule.lift (Submonoid.powers (g i))
        (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M) (hgi_unit_gigj i j)
  let rR : ∀ i j, LocalizedModule.Away (g j) M →ₗ[R] LocalizedModule.Away (g i * g j) M :=
    fun i j =>
      IsLocalizedModule.lift (Submonoid.powers (g j))
        (LocalizedModule.mkLinearMap (Submonoid.powers (g j)) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M) (hgj_unit_gigj i j)
  let res : ∀ i, LocalizedModule.Away h M →ₗ[Rh] LocalizedModule.Away (g i) M := fun i =>
    (resR i).extendScalarsOfIsLocalization (Submonoid.powers h) Rh
  let l : ∀ i j, LocalizedModule.Away (g i) M →ₗ[Rh] LocalizedModule.Away (g i * g j) M :=
    fun i j => (lR i j).extendScalarsOfIsLocalization (Submonoid.powers h) Rh
  let r : ∀ i j, LocalizedModule.Away (g j) M →ₗ[Rh] LocalizedModule.Away (g i * g j) M :=
    fun i j => (rR i j).extendScalarsOfIsLocalization (Submonoid.powers h) Rh
  -- Step 5: `IsLocalizedModule.Away` instances over `Rh` and compatibility `l ∘ res = r ∘ res`.
  have mkIsLoc : ∀ (a : R) {N : Type _} [AddCommGroup N] [Module R N] [Module Rh N]
      [IsScalarTower R Rh N]
      (fM : M →ₗ[R] N) [IsLocalizedModule.Away a fM]
      (fH : LocalizedModule.Away h M →ₗ[Rh] N)
      (hcomp : ∀ x : M, fH (LocalizedModule.mkLinearMap (Submonoid.powers h) M x) = fM x),
      IsLocalizedModule.Away (algebraMap R Rh a) fH := by
    intro a N _ _ _ _ fM _ fH hcomp
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      have huR : IsUnit (algebraMap R (Module.End R N) (a ^ k)) :=
        IsLocalizedModule.map_units (S := Submonoid.powers a) fM ⟨a ^ k, k, rfl⟩
      let u := huR.unit
      let invR : Module.End R N := ↑u⁻¹
      refine ⟨⟨algebraMap Rh (Module.End Rh N) ((algebraMap R Rh a) ^ k),
        invR.extendScalarsOfIsLocalization (Submonoid.powers h) Rh, ?_, ?_⟩, rfl⟩
      · ext y
        change (algebraMap R Rh a) ^ k • invR y = y
        rw [← map_pow, algebraMap_smul]
        exact LinearMap.congr_fun u.mul_inv y
      · ext y
        change invR ((algebraMap R Rh a) ^ k • y) = y
        rw [← map_pow, algebraMap_smul]
        exact LinearMap.congr_fun u.inv_mul y
    · intro y
      obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers a) fM y
      refine ⟨(LocalizedModule.mkLinearMap (Submonoid.powers h) M x, ⟨(algebraMap R Rh a) ^ k, k, rfl⟩), ?_⟩
      change (algebraMap R Rh a) ^ k • y = fH (LocalizedModule.mkLinearMap (Submonoid.powers h) M x)
      rw [← map_pow, algebraMap_smul, hcomp]
      exact hx
    · intro x₁ x₂ hEq
      obtain ⟨⟨m₁, ⟨_, k₁, rfl⟩⟩, hm₁⟩ :=
        IsLocalizedModule.surj (Submonoid.powers h) (LocalizedModule.mkLinearMap (Submonoid.powers h) M) x₁
      obtain ⟨⟨m₂, ⟨_, k₂, rfl⟩⟩, hm₂⟩ :=
        IsLocalizedModule.surj (Submonoid.powers h) (LocalizedModule.mkLinearMap (Submonoid.powers h) M) x₂
      have hmEq : fM (h ^ k₂ • m₁) = fM (h ^ k₁ • m₂) := by
        rw [← hcomp, ← hcomp,
          (LocalizedModule.mkLinearMap (Submonoid.powers h) M).map_smul,
          (LocalizedModule.mkLinearMap (Submonoid.powers h) M).map_smul]
        change fH (h ^ k₂ • LocalizedModule.mkLinearMap (Submonoid.powers h) M m₁) =
          fH (h ^ k₁ • LocalizedModule.mkLinearMap (Submonoid.powers h) M m₂)
        rw [← hm₁, ← hm₂]
        change fH (h ^ k₂ • (h ^ k₁ • x₁)) = fH (h ^ k₁ • (h ^ k₂ • x₂))
        rw [smul_smul, smul_smul, mul_comm (h ^ k₂),
          ← algebraMap_smul Rh (h ^ k₁ * h ^ k₂) x₁,
          ← algebraMap_smul Rh (h ^ k₁ * h ^ k₂) x₂,
          fH.map_smul, fH.map_smul, hEq]
      obtain ⟨⟨_, p, rfl⟩, hp⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) hmEq
      refine ⟨⟨(algebraMap R Rh a) ^ p, p, rfl⟩, ?_⟩
      have hmk := congrArg (LocalizedModule.mkLinearMap (Submonoid.powers h) M) hp
      simp only [Submonoid.smul_def, map_smul] at hmk
      change a ^ p • (h ^ k₂ • (LocalizedModule.mkLinearMap (Submonoid.powers h) M m₁)) =
        a ^ p • (h ^ k₁ • (LocalizedModule.mkLinearMap (Submonoid.powers h) M m₂)) at hmk
      rw [← hm₁, ← hm₂] at hmk
      change a ^ p • (h ^ k₂ • (h ^ k₁ • x₁)) = a ^ p • (h ^ k₁ • (h ^ k₂ • x₂)) at hmk
      have hunit : IsUnit (algebraMap R Rh (h ^ (k₂ + k₁))) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (S := Rh) h).pow (k₂ + k₁)
      have hsmul : hunit.unit • ((algebraMap R Rh a) ^ p • x₁) =
          hunit.unit • ((algebraMap R Rh a) ^ p • x₂) := by
        rw [Units.smul_def, Units.smul_def, hunit.unit_spec,
          ← map_pow, algebraMap_smul, algebraMap_smul, algebraMap_smul, algebraMap_smul,
          smul_comm (h ^ (k₂ + k₁)), smul_comm (h ^ (k₂ + k₁)), pow_add, mul_smul, mul_smul]
        simpa only [smul_smul, mul_comm (h ^ k₁)] using hmk
      have hcancel := congrArg (hunit.unit⁻¹ • ·) hsmul
      change (algebraMap R Rh a) ^ p • x₁ = (algebraMap R Rh a) ^ p • x₂
      simpa only [inv_smul_smul] using hcancel
  have isLocRes : ∀ i, IsLocalizedModule.Away (algebraMap R Rh (g i)) (res i) := fun i =>
    mkIsLoc (g i) (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) (res i) fun x => by
      change IsLocalizedModule.lift (Submonoid.powers h)
        (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) (hh_unit_gi i)
        (LocalizedModule.mkLinearMap (Submonoid.powers h) M x) = _
      exact IsLocalizedModule.lift_apply (Submonoid.powers h) _ _ _ x
  have isLocComp : ∀ i j,
      IsLocalizedModule.Away (algebraMap R Rh (g i) * algebraMap R Rh (g j))
        ((l i j).comp (res i)) := fun i j => by
    rw [← map_mul]
    exact mkIsLoc (g i * g j) (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M)
      ((l i j).comp (res i)) fun x => by
        change lR i j (resR i (LocalizedModule.mkLinearMap (Submonoid.powers h) M x)) = _
        rw [IsLocalizedModule.lift_apply, IsLocalizedModule.lift_apply]
  have hlr : ∀ i j, (l i j).comp (res i) = (r i j).comp (res j) := fun i j => by
    have hR : ((l i j).comp (res i)).restrictScalars R = ((r i j).comp (res j)).restrictScalars R := by
      apply IsLocalizedModule.ext (Submonoid.powers h)
        (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
      · rintro ⟨_, k, rfl⟩
        rw [map_pow]
        exact (hh_unit_gigj i j).pow k
      · ext x
        change lR i j (resR i (LocalizedModule.mkLinearMap (Submonoid.powers h) M x)) =
          rR i j (resR j (LocalizedModule.mkLinearMap (Submonoid.powers h) M x))
        rw [IsLocalizedModule.lift_apply, IsLocalizedModule.lift_apply,
          IsLocalizedModule.lift_apply, IsLocalizedModule.lift_apply]
    ext x
    exact LinearMap.congr_fun hR x
  -- Step 6: Apply `IsLocalizedModule.Away.injective_pi_and_exact_of_span_range_eq_top`.
  obtain ⟨hinj, hexact⟩ :=
    Stacks.IsLocalizedModule.Away.injective_pi_and_exact_of_span_range_eq_top
      (R := Rh) (M := LocalizedModule.Away h M) (f := fun i => algebraMap R Rh (g i))
      res l r hspan_Rh hlr
  have hs_ker : (LinearMap.pi fun p : ι × ι =>
      (l p.1 p.2).comp (LinearMap.proj p.1) - (r p.1 p.2).comp (LinearMap.proj p.2)) s = 0 := by
    funext ⟨i, j⟩
    simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Pi.zero_apply, sub_eq_zero]
    exact hcompat i j (hgi_unit_gigj i j) (hgj_unit_gigj i j)
  obtain ⟨t, ht⟩ := (hexact s).mp hs_ker
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    exact congrFun ht i
  · intro t' ht'
    apply hinj
    funext i
    exact (ht' i (hh_unit_gi i)).trans (congrFun ht i).symm

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.GCDMonoid.Finset

public section

namespace HodgeAtoms

/-- In a factorial domain `A` with fraction field `K`, a finite family of elements of `K`, not all
zero, has an element `h ≠ 0` that carries it into `A` and divides every element of `K` that carries
it into `A`. -/
theorem exists_colon_generator_of_ufd {A K I : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] (t : Finset I)
    (y : I → K) (hy : ∃ i ∈ t, y i ≠ 0) :
    ∃ h : K, h ≠ 0 ∧ (∀ i ∈ t, h * y i ∈ (algebraMap A K).range) ∧
      ∀ c : K, (∀ i ∈ t, c * y i ∈ (algebraMap A K).range) → c / h ∈ (algebraMap A K).range := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  obtain ⟨⟨b, hb⟩, hbt⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (t.image y)
  have hb0 : algebraMap A K b ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hb (hinj (h0.trans (map_zero _).symm))
  have hx : ∀ i, ∃ x : A, i ∈ t → algebraMap A K x = algebraMap A K b * y i := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨x, hx⟩ := hbt (y i) (Finset.mem_image_of_mem y hi)
      exact ⟨x, fun _ => hx.trans (Algebra.smul_def _ _)⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hx
  obtain ⟨i₀, hi₀, hyi₀⟩ := hy
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd x ⟨i₀, hi₀⟩
  obtain ⟨d, hd⟩ : ∃ d, d = t.gcd x := ⟨_, rfl⟩
  have hd0 : algebraMap A K d ≠ 0 := by
    intro h0
    have h1 : d = 0 := hinj (h0.trans (map_zero _).symm)
    have h2 := hx i₀ hi₀
    rw [hg i₀ hi₀, ← hd, h1, zero_mul, map_zero] at h2
    exact mul_ne_zero hb0 hyi₀ h2.symm
  have hgi : ∀ i ∈ t, algebraMap A K b / algebraMap A K d * y i = algebraMap A K (g i) := by
    intro i hi
    rw [div_mul_eq_mul_div, div_eq_iff hd0, ← hx i hi, hg i hi, ← hd, map_mul, mul_comm]
  refine ⟨algebraMap A K b / algebraMap A K d, div_ne_zero hb0 hd0,
    fun i hi => ⟨g i, (hgi i hi).symm⟩, fun c hc => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = algebraMap A K b / algebraMap A K d := ⟨_, rfl⟩
  have hh0 : h ≠ 0 := hh ▸ div_ne_zero hb0 hd0
  rw [← hh]
  obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective (A := A) (c / h)
  have hv0 : algebraMap A K v ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hv (hinj (h0.trans (map_zero _).symm))
  have hdvd : ∀ i ∈ t, v ∣ u * g i := by
    intro i hi
    obtain ⟨z, hz⟩ := hc i hi
    refine ⟨z, hinj ?_⟩
    have h1 : c * y i = c / h * algebraMap A K (g i) := by
      rw [← hgi i hi, ← hh, ← mul_assoc, div_mul_cancel₀ _ hh0]
    rw [map_mul, map_mul, hz, h1, ← huv, div_mul_eq_mul_div, mul_div_cancel₀ _ hv0]
  have hvu : v ∣ u := by
    have h1 : v ∣ u * t.gcd g :=
      (Finset.dvd_gcd hdvd).trans (Finset.gcd_mul_left' t g u).dvd
    rwa [hg1, mul_one] at h1
  obtain ⟨w, rfl⟩ := hvu
  exact ⟨w, by rw [← huv, map_mul, mul_div_cancel_left₀ _ hv0]⟩

/-- Let `R` be a noetherian domain with factorial localization `A` at a prime `p`, let `K` be its
fraction field and `l : M → K` a nonzero linear map from a finite module. After inverting some `f`
outside `p`, the elements of `K` that carry the image of `l` into the ring are the multiples of one
element `h`. -/
theorem exists_colon_generator {R M K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Field K] [Algebra R K] [IsFractionRing R K]
    (l : M →ₗ[R] K) (s : M) (hs : l s ≠ 0) (p : Ideal R) [p.IsPrime] (A : Type*) [CommRing A]
    [IsDomain A] [Algebra R A] [IsLocalization.AtPrime A p] [Algebra A K] [IsScalarTower R A K]
    [IsFractionRing A K] [UniqueFactorizationMonoid A] :
    ∃ f ∉ p, ∃ h : K, h ≠ 0 ∧ (∀ m, algebraMap R K f * (h * l m) ∈ (algebraMap R K).range) ∧
      ∀ c : K, (∀ m, c * l m ∈ (algebraMap R K).range) →
        algebraMap R K f * (c / h) ∈ (algebraMap R K).range := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hspan : ∀ c : K, (∀ m ∈ t, c * l m ∈ (algebraMap R K).range) →
      ∀ m, c * l m ∈ (algebraMap R K).range := by
    intro c hc m
    have hm : m ∈ Submodule.span R (t : Set M) := ht ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => exact hc m hm
    | zero => exact ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul, Algebra.smul_def, mul_left_comm]
      exact mul_mem ⟨r, rfl⟩ hx
  have hne : ∃ m ∈ t, l m ≠ 0 := by
    by_contra h0
    push Not at h0
    refine hs ?_
    have hm : s ∈ Submodule.span R (t : Set M) := ht ▸ Submodule.mem_top
    have h1 : Submodule.span R (t : Set M) ≤ LinearMap.ker l :=
      Submodule.span_le.mpr fun m hm => h0 m hm
    exact h1 hm
  obtain ⟨h, hh, hht, hgen⟩ := exists_colon_generator_of_ufd (A := A) t (fun m => l m) hne
  -- a denominator outside `p` for a finite family of elements of the localization
  have hden : ∀ (T : Finset K), (∀ z ∈ T, z ∈ (algebraMap A K).range) →
      ∃ f ∉ p, ∀ z ∈ T, algebraMap R K f * z ∈ (algebraMap R K).range := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact ⟨1, fun h1 => (inferInstance : p.IsPrime).ne_top
        ((Ideal.eq_top_iff_one p).mpr h1), fun z hz => absurd hz (Finset.notMem_empty z)⟩
    | insert z T _ ih =>
      obtain ⟨f, hf, hfT⟩ := ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
      obtain ⟨y, hy⟩ := hT z (Finset.mem_insert_self z T)
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj p.primeCompl y
      refine ⟨f * b, fun h1 => ((inferInstance : p.IsPrime).mem_or_mem h1).elim hf b.2,
        fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · refine ⟨f * a, ?_⟩
        rw [map_mul, map_mul, mul_assoc, IsScalarTower.algebraMap_apply R A K a, ← hab, map_mul,
          hy, ← IsScalarTower.algebraMap_apply R A K, mul_comm w]
      · rw [map_mul, mul_right_comm]
        exact mul_mem (hfT w hw) ⟨_, rfl⟩
  let C : Submodule R K :=
    { carrier := {c | ∀ m, c * l m ∈ (algebraMap R K).range}
      add_mem' := fun ha hb m => by rw [add_mul]; exact add_mem (ha m) (hb m)
      zero_mem' := fun m => ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := fun r c hc m => by
        rw [Algebra.smul_def, mul_assoc]; exact mul_mem ⟨r, rfl⟩ (hc m) }
  have hCle : C ≤ Submodule.span R {(l s)⁻¹} := by
    intro c hc
    obtain ⟨r, hr⟩ := hc s
    refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
    rw [Algebra.smul_def, hr, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  have hCfg : C.FG := by
    have : IsNoetherian R (Submodule.span R {(l s)⁻¹}) :=
      isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton _)
    exact isNoetherian_submodule.mp this C hCle
  obtain ⟨g, hg⟩ := hCfg
  have hgA : ∀ c ∈ g, c / h ∈ (algebraMap A K).range := by
    intro c hc
    refine hgen c fun m _ => ?_
    have h1 : c ∈ C := hg ▸ Submodule.subset_span hc
    obtain ⟨r, hr⟩ := h1 m
    exact ⟨algebraMap R A r, by rw [← IsScalarTower.algebraMap_apply R A K, hr]⟩
  obtain ⟨f, hf, hfT⟩ := hden (t.image (fun m => h * l m) ∪ g.image (fun c => c / h)) (by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
      exact hht m hm
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      exact hgA c hc)
  refine ⟨f, hf, h, hh, fun m => ?_, fun c hc => ?_⟩
  · rw [← mul_assoc]
    refine hspan _ (fun m hm => ?_) m
    rw [mul_assoc]
    exact hfT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
  · have h1 : c ∈ Submodule.span R (g : Set K) := hg.symm ▸ (hc : c ∈ C)
    clear hc
    induction h1 using Submodule.span_induction with
    | mem c hc => exact hfT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    | zero => exact ⟨0, by rw [map_zero, zero_div, mul_zero]⟩
    | add x y _ _ hx hy => rw [add_div, mul_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, mul_div_assoc, mul_left_comm]
      exact mul_mem ⟨r, rfl⟩ hx

end HodgeAtoms

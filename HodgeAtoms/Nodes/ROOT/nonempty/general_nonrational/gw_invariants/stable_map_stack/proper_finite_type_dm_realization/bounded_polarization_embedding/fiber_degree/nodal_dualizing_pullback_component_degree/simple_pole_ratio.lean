module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Unramified.LocalRing

public section

open IsLocalRing TensorProduct
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

/-- A uniformizer of a discrete valuation ring over an algebraically closed field `K` has nonzero
differential in the fraction field, once all differentials of the ring are multiples of it. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.uniformizer_differential_ne_zero"]
theorem D_uniformizer_ne_zero {K S L : Type u} [Field K] [IsAlgClosed K] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra K S] [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] [IsScalarTower K S L] [Algebra.EssFiniteType K L]
    (u : S) (hu : Irreducible u)
    (hdu : ∀ s : S, ∃ g : S, KaehlerDifferential.D K S s = g • KaehlerDifferential.D K S u) :
    KaehlerDifferential.D K L (algebraMap S L u) ≠ 0 := by
  intro h0
  have hS : ∀ s : S, KaehlerDifferential.D K L (algebraMap S L s) = 0 := by
    intro s
    obtain ⟨g, hg⟩ := hdu s
    have h := congrArg (KaehlerDifferential.map K K S L) hg
    rw [map_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D, h0, smul_zero] at h
    exact h
  have hL : ∀ x : L, KaehlerDifferential.D K L x = 0 := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have hb0 : algebraMap S L b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr (nonZeroDivisors.ne_zero hb)
    have h := (KaehlerDifferential.D K L).leibniz (algebraMap S L a / algebraMap S L b)
      (algebraMap S L b)
    rw [div_mul_cancel₀ _ hb0, hS, hS, smul_zero, zero_add] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hb0
  have hsub : Subsingleton Ω[L⁄K] := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x ∈ Submodule.span L (Set.range (KaehlerDifferential.D K L)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have hle : Submodule.span L (Set.range (KaehlerDifferential.D K L)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact hL y
    exact hle hx
  have hunr : Algebra.FormallyUnramified K L := ⟨hsub⟩
  have hfin : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  obtain ⟨k, hk⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2
    (algebraMap S L u)
  have hku : algebraMap K S k = u := by
    apply IsFractionRing.injective S L
    rw [← IsScalarTower.algebraMap_apply, hk]
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hu.ne_zero (by rw [← hku, map_zero])
  exact hu.not_isUnit (hku ▸ (IsUnit.mk0 k hk0).map (algebraMap K S))

/-- The ratio of two differentials with a simple pole. Let `S` be an unramified local extension of
the discrete valuation ring `O`, let `ω` generate the differentials of `O`, and let `u` be a
uniformizer of `S` whose differential generates those of `S`. If `u r ω = c du` with `c` a unit of
`S` and `r` in the fraction field of `O`, then `r` is a unit of `O` divided by a uniformizer. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.simple_pole_ratio"]
theorem exists_unit_eq_mul_uniformizer_of_simple_pole {K O S F L : Type u} [Field K]
    [IsAlgClosed K]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra K O]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra K S]
    [Algebra O S] [IsScalarTower K O S] [IsLocalHom (algebraMap O S)]
    [Algebra.FormallyUnramified O S] [Algebra.EssFiniteType O S]
    [Field F] [Algebra O F] [IsFractionRing O F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [IsScalarTower K S L]
    [Algebra.EssFiniteType K L] (ι : F →+* L)
    (hι : ∀ a : O, ι (algebraMap O F a) = algebraMap S L (algebraMap O S a))
    (ω : Ω[O⁄K]) (hω : ∀ x : Ω[O⁄K], ∃ a : O, x = a • ω)
    (u : S) (hu : Irreducible u)
    (hdu : ∀ s : S, ∃ g : S, KaehlerDifferential.D K S s = g • KaehlerDifferential.D K S u)
    (r : F) (c : S) (hc : IsUnit c)
    (hr : (algebraMap S L u * ι r) •
        KaehlerDifferential.map K K S L (KaehlerDifferential.map K K O S ω) =
      algebraMap S L c • KaehlerDifferential.D K L (algebraMap S L u))
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ x : Oˣ, r * algebraMap O F ϖ = algebraMap O F x := by
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hsmul : ∀ (s : S) (x : Ω[S⁄K]), KaehlerDifferential.map K K S L (s • x) =
      algebraMap S L s • KaehlerDifferential.map K K S L x := fun s x => by
    rw [map_smul, algebraMap_smul]
  -- the differential of `u` is a multiple of `ω`
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange K O S) := by
    intro x
    exact (KaehlerDifferential.exact_mapBaseChange_map K O S x).mp (Subsingleton.elim _ _)
  have h₁ : ∃ g : S, KaehlerDifferential.D K S u = g • KaehlerDifferential.map K K O S ω := by
    obtain ⟨z, hz⟩ := hsurj (KaehlerDifferential.D K S u)
    rw [← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | tmul s x =>
      obtain ⟨a, rfl⟩ := hω x
      exact ⟨s * algebraMap O S a, by
        rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, mul_smul, algebraMap_smul]⟩
    | add x y hx hy =>
      obtain ⟨g, hg⟩ := hx
      obtain ⟨g', hg'⟩ := hy
      exact ⟨g + g', by rw [map_add, hg, hg', add_smul]⟩
  -- `ω` is a multiple of the differential of `u`
  have h₂ : ∃ g : S, KaehlerDifferential.map K K O S ω = g • KaehlerDifferential.D K S u := by
    have hx : KaehlerDifferential.map K K O S ω ∈
        Submodule.span S (Set.range (KaehlerDifferential.D K S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have hle : Submodule.span S (Set.range (KaehlerDifferential.D K S)) ≤
        Submodule.span S {KaehlerDifferential.D K S u} := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      obtain ⟨g, hg⟩ := hdu s
      exact Submodule.mem_span_singleton.mpr ⟨g, hg.symm⟩
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp (hle hx)
    exact ⟨g, hg.symm⟩
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨g', hg'⟩ := h₂
  have hne := D_uniformizer_ne_zero (K := K) (L := L) u hu hdu
  have hωL : KaehlerDifferential.map K K S L (KaehlerDifferential.map K K O S ω) =
      algebraMap S L g' • KaehlerDifferential.D K L (algebraMap S L u) := by
    rw [hg', hsmul, KaehlerDifferential.map_D]
  have hgg : g * g' = 1 := by
    apply hinj
    have h := congrArg (KaehlerDifferential.map K K S L) hg
    rw [hsmul, hωL, smul_smul, KaehlerDifferential.map_D] at h
    have h' : (1 - algebraMap S L g * algebraMap S L g') •
        KaehlerDifferential.D K L (algebraMap S L u) = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    rw [map_mul, map_one]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hne)).symm
  have hr' : algebraMap S L u * ι r = algebraMap S L (c * g) := by
    rw [hωL, smul_smul] at hr
    have h' : (algebraMap S L u * ι r * algebraMap S L g' - algebraMap S L c) •
        KaehlerDifferential.D K L (algebraMap S L u) = 0 := by
      rw [sub_smul, hr, sub_self]
    have h := sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hne)
    have hgL : algebraMap S L g' * algebraMap S L g = 1 := by
      rw [← map_mul, mul_comm g' g, hgg, map_one]
    rw [map_mul, ← h, mul_assoc _ (algebraMap S L g'), hgL, mul_one]
  -- the extension preserves uniformizers
  have hunif : ∀ {π : O}, Irreducible π → Irreducible (algebraMap O S π) := by
    intro π hπ
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← Algebra.FormallyUnramified.map_maximalIdeal (R := O) (S := S), hπ.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_of_irreducible S hu (hunif hϖ)
  -- so `r ϖ` is a unit of `S`
  have hunit : ι (r * algebraMap O F ϖ) = algebraMap S L (c * g * e) := by
    rw [map_mul, hι, ← he, map_mul, ← mul_assoc, mul_comm (ι r), hr', ← map_mul]
  have hcge : IsUnit (c * g * e) := (hc.mul (IsUnit.of_mul_eq_one g' hgg)).mul e.isUnit
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := O) (r * algebraMap O F ϖ)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : algebraMap O F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hb0
  have hS : algebraMap O S a = c * g * e * algebraMap O S b := by
    apply hinj
    have h : algebraMap O F a = r * algebraMap O F ϖ * algebraMap O F b := by
      rw [← hab, div_mul_cancel₀ _ hbF]
    have h' := congrArg ι h
    rw [map_mul ι _ (algebraMap O F b), hunit, hι, hι] at h'
    exact h'.trans (map_mul (algebraMap S L) _ _).symm
  have hOS : ∀ x : O, x ≠ 0 → algebraMap O S x ≠ 0 := fun x hx h => by
    have hxF : ι (algebraMap O F x) = 0 := by rw [hι, h, map_zero]
    exact hx (IsFractionRing.injective O F ((map_eq_zero ι).mp hxF |>.trans (map_zero _).symm))
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hS
    exact mul_ne_zero hcge.ne_zero (hOS b hb0) hS.symm
  obtain ⟨m, x, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨n, y, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  obtain ⟨z, hz⟩ := hcge
  have hmn : m = n := by
    refine IsDiscreteValuationRing.unit_mul_pow_congr_pow (hunif hϖ) (hunif hϖ)
      (Units.map (algebraMap O S : O →* S) x) (z * Units.map (algebraMap O S : O →* S) y) m n ?_
    rw [← hz, map_mul, map_mul, map_pow, map_pow] at hS
    rw [Units.val_mul, Units.coe_map, Units.coe_map, mul_assoc]
    exact hS
  subst hmn
  refine ⟨x * y⁻¹, ?_⟩
  have hϖF : algebraMap O F (ϖ ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr (pow_ne_zero m hϖ.ne_zero)
  rw [← hab, map_mul, map_mul, mul_div_mul_right _ _ hϖF, div_eq_iff
    ((y.isUnit.map (algebraMap O F)).ne_zero), ← map_mul, Units.val_mul, mul_assoc,
    Units.inv_mul, mul_one]

end HodgeAtoms

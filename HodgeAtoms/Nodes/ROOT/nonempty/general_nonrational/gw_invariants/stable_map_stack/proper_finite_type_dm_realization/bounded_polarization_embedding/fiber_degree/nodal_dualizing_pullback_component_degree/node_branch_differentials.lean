module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_origin_ideal
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Unramified.Basic

public section

open IsLocalRing MvPolynomial TensorProduct
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

/-- On a branch of a node every function on the branch is a quotient of functions restricted from
the chart, with a denominator that is a unit on the branch. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_branch_surjective"]
theorem exists_isUnit_fraction_of_node_branch {K E S : Type*} [Field K] [CommRing E]
    [Algebra (MvPolynomial (Fin 2) K) E] [Algebra.Etale (MvPolynomial (Fin 2) K) E]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (φ : E →+* S)
    (i j : Fin 2) (hij : i ≠ j)
    (hi : φ (algebraMap (MvPolynomial (Fin 2) K) E (X i)) = 0)
    (hj : Irreducible (φ (algebraMap (MvPolynomial (Fin 2) K) E (X j))))
    (hfrac : ∀ s : S, ∃ a b : E, φ b ≠ 0 ∧ s * φ b = φ a) (s : S) :
    ∃ a b : E, IsUnit (φ b) ∧ s * φ b = φ a := by
  let w : Ideal E := (maximalIdeal S).comap φ
  have hw : w.IsPrime := Ideal.comap_isPrime φ _
  set x : Fin 2 → E := fun k => algebraMap (MvPolynomial (Fin 2) K) E (X k) with hx
  have hxw : ∀ k, x k ∈ w := by
    intro k
    by_cases hk : k = j
    · subst hk
      exact (mem_maximalIdeal _).mpr hj.not_isUnit
    · have hki : k = i := by omega
      subst hki
      change φ (x k) ∈ maximalIdeal S
      rw [show φ (x k) = 0 from hi]
      exact zero_mem _
  have hmax := maximalIdeal_localization_eq_span_coordinates (K := K) w hxw
  let Ew := Localization.AtPrime w
  have hunit : ∀ y : w.primeCompl, IsUnit (φ y) := fun y => by
    by_contra h
    exact y.2 ((mem_maximalIdeal _).mpr h)
  let ψ : Ew →+* S := IsLocalization.lift hunit
  have hψ : ∀ x : E, ψ (algebraMap E Ew x) = φ x := fun x => IsLocalization.lift_eq hunit x
  let u : S := φ (x j)
  have hu : Irreducible u := hj
  -- a nonunit of the local ring is a multiple of `u` on the branch
  have hstep : ∀ e ∈ maximalIdeal Ew, ∃ e' : Ew, ψ e = ψ e' * u := by
    intro e he
    rw [hmax, Ideal.mem_span_pair] at he
    obtain ⟨c, d, rfl⟩ := he
    have hk : ∀ k : Fin 2, k = i ∨ k = j := by omega
    have hz : ∀ k : Fin 2, ∃ f : Ew, ψ (algebraMap E Ew (x k)) = ψ f * u := by
      intro k
      rcases hk k with rfl | rfl
      · exact ⟨0, by rw [hψ, show φ (x k) = 0 from hi, map_zero, zero_mul]⟩
      · exact ⟨1, by rw [hψ, map_one, one_mul]⟩
    obtain ⟨f₀, hf₀⟩ := hz 0
    obtain ⟨f₁, hf₁⟩ := hz 1
    refine ⟨c * f₀ + d * f₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul]
    change ψ c * ψ (algebraMap E Ew (x 0)) + ψ d * ψ (algebraMap E Ew (x 1)) = _
    rw [hf₀, hf₁]
    ring
  have hloc : ∀ e : Ew, IsUnit (ψ e) → IsUnit e := by
    intro e he
    by_contra h
    obtain ⟨e', he'⟩ := hstep e ((mem_maximalIdeal _).mpr h)
    rw [he'] at he
    exact hu.not_isUnit (isUnit_of_mul_isUnit_right he)
  have hpow : ∀ (m : ℕ) (e : Ew) (z : Sˣ), ψ e = z * u ^ m →
      ∃ f : Ewˣ, ψ e = ψ f * u ^ m := by
    intro m
    induction m with
    | zero =>
      intro e z hz
      rw [pow_zero, mul_one] at hz
      obtain ⟨f, hf⟩ := hloc e (hz ▸ z.isUnit)
      exact ⟨f, by rw [hf, pow_zero, mul_one]⟩
    | succ m ih =>
      intro e z hz
      have he : e ∈ maximalIdeal Ew := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro h
        have h' := h.map ψ
        rw [hz, pow_succ, ← mul_assoc] at h'
        exact hu.not_isUnit (isUnit_of_mul_isUnit_right h')
      obtain ⟨e', he'⟩ := hstep e he
      have h : ψ e' = z * u ^ m := by
        apply mul_right_cancel₀ hu.ne_zero
        rw [← he', hz, pow_succ, mul_assoc]
      obtain ⟨f, hf⟩ := ih e' z h
      exact ⟨f, by rw [he', hf, pow_succ, mul_assoc]⟩
  have hsurj : ∃ e : Ew, ψ e = s := by
    by_cases hs : s = 0
    · exact ⟨0, by rw [map_zero, hs]⟩
    obtain ⟨a, b, hb, hab⟩ := hfrac s
    have ha : φ a ≠ 0 := by
      rw [← hab]
      exact mul_ne_zero hs hb
    obtain ⟨m, z₁, h₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hu
    obtain ⟨n, z₂, h₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hu
    obtain ⟨f₁, hf₁⟩ := hpow m (algebraMap E Ew a) z₁ (by rw [hψ, h₁])
    obtain ⟨f₂, hf₂⟩ := hpow n (algebraMap E Ew b) z₂ (by rw [hψ, h₂])
    rw [hψ] at hf₁ hf₂
    rw [hf₁, hf₂] at hab
    have hf : ψ (↑f₂⁻¹ : Ew) * ψ f₂ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have hmn : n ≤ m := by
      by_contra hlt
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
      have h : s * ψ f₂ * u ^ (k + 1) = ψ f₁ := by
        apply mul_right_cancel₀ (pow_ne_zero m hu.ne_zero)
        rw [← hab]
        ring
      have hun : IsUnit (s * ψ f₂ * u ^ (k + 1)) := h ▸ f₁.isUnit.map ψ
      rw [pow_succ, ← mul_assoc] at hun
      exact hu.not_isUnit (isUnit_of_mul_isUnit_right hun)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine ⟨f₁ * ↑f₂⁻¹ * algebraMap E Ew (x j) ^ k, ?_⟩
    have h : s * ψ f₂ = ψ f₁ * u ^ k := by
      apply mul_right_cancel₀ (pow_ne_zero n hu.ne_zero)
      rw [mul_assoc, hab, pow_add]
      ring
    rw [map_mul, map_mul, map_pow, hψ]
    calc ψ f₁ * ψ (↑f₂⁻¹ : Ew) * u ^ k = (ψ f₁ * u ^ k) * ψ (↑f₂⁻¹ : Ew) := by ring
      _ = s * (ψ (↑f₂⁻¹ : Ew) * ψ f₂) := by rw [← h]; ring
      _ = s := by rw [hf, mul_one]
  obtain ⟨e, he⟩ := hsurj
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq w.primeCompl e
  refine ⟨a, b, hunit b, ?_⟩
  rw [← he, ← hψ, ← hψ, ← map_mul, IsLocalization.mk'_spec]

/-- On a branch of a node the differential of the surviving coordinate generates all
differentials. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_branch_differentials"]
theorem exists_D_eq_smul_D_coordinate_of_node_branch {K E S : Type u} [Field K] [CommRing E]
    [Algebra (MvPolynomial (Fin 2) K) E] [Algebra.Etale (MvPolynomial (Fin 2) K) E]
    [Algebra K E] [IsScalarTower K (MvPolynomial (Fin 2) K) E]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra K S] (φ : E →ₐ[K] S)
    (i j : Fin 2) (hij : i ≠ j)
    (hi : φ (algebraMap (MvPolynomial (Fin 2) K) E (X i)) = 0)
    (hj : Irreducible (φ (algebraMap (MvPolynomial (Fin 2) K) E (X j))))
    (hfrac : ∀ s : S, ∃ a b : E, φ b ≠ 0 ∧ s * φ b = φ a) (s : S) :
    ∃ g : S, KaehlerDifferential.D K S s =
      g • KaehlerDifferential.D K S (φ (algebraMap (MvPolynomial (Fin 2) K) E (X j))) := by
  let P := MvPolynomial (Fin 2) K
  let Q : Submodule S Ω[S⁄K] :=
    Submodule.span S {KaehlerDifferential.D K S (φ (algebraMap P E (X j)))}
  letI : Algebra E S := φ.toRingHom.toAlgebra
  have halg : ∀ e : E, algebraMap E S e = φ e := fun _ => rfl
  have : IsScalarTower K E S := IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  have hP : ∀ y : Ω[P⁄K], KaehlerDifferential.map K K E S (KaehlerDifferential.map K K P E y) ∈ Q := by
    intro y
    have hy : y ∈ Submodule.span P (Set.range (KaehlerDifferential.mvPolynomialBasis K (Fin 2))) := by
      rw [Module.Basis.span_eq]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D,
        KaehlerDifferential.map_D, halg]
      by_cases hk : k = j
      · subst hk
        exact Submodule.mem_span_singleton_self _
      · have hki : k = i := by omega
        subst hki
        rw [hi, map_zero]
        exact zero_mem _
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul, ← algebraMap_smul E c, map_smul, ← algebraMap_smul S (algebraMap P E c)]
      exact Q.smul_mem _ ha
  have hE : ∀ e : E, KaehlerDifferential.D K S (φ e) ∈ Q := by
    intro e
    obtain ⟨z, hz⟩ : ∃ z, KaehlerDifferential.mapBaseChange K P E z = KaehlerDifferential.D K E e :=
      (KaehlerDifferential.exact_mapBaseChange_map K P E _).mp (Subsingleton.elim _ _)
    rw [← halg, ← KaehlerDifferential.map_D K K E S, ← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul c y =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, ← algebraMap_smul S c]
      exact Q.smul_mem _ (hP y)
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  obtain ⟨a, b, hb, hab⟩ := exists_isUnit_fraction_of_node_branch (K := K) φ.toRingHom i j hij hi hj
    hfrac s
  have hb' : IsUnit (φ b) := hb
  have hab' : s * φ b = φ a := hab
  have h := (KaehlerDifferential.D K S).leibniz s (φ b)
  rw [hab'] at h
  have hmem : φ b • KaehlerDifferential.D K S s ∈ Q := by
    rw [← sub_eq_iff_eq_add'.mpr h]
    exact sub_mem (hE a) (Q.smul_mem _ (hE b))
  obtain ⟨c, hc⟩ := hb'
  have hs : KaehlerDifferential.D K S s ∈ Q := by
    have h' := Q.smul_mem (↑c⁻¹ : S) hmem
    rwa [← hc, smul_smul, Units.inv_mul, one_smul] at h'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨g, hg.symm⟩

end HodgeAtoms

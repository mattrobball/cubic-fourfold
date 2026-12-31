module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

/-- Substituting series without constant term at the class zero does not change the
constant coefficient at the class zero. -/
theorem novikovSuperSubstitution_origin {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) {V : K → 𝓡[par, energy, L, D]}
    (hV : ∀ a, ((V a).coeff 0).coeff 0 = 0) {f out : 𝓡[par, energy, L, D]}
    (h : NovikovSuperSubstitution par energy V f out) :
    (out.coeff 0).coeff 0 = (f.coeff 0).coeff 0 := by
  classical
  have h0 (β : D) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  rw [novikovSuperSubstitution_coeff_eq_sum h 0 0 {(0, 0)} fun t ht => ?_, Finset.sum_singleton]
  · rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
      NovikovSeries.coeff_single_same]
    refine (congrArg _ (SuperMvPowerSeries.coeff_monomial_same (oddSquarefree_iff.mpr
      fun i _ => by rw [Finsupp.zero_apply]; exact Nat.zero_le _) 1)).trans (mul_one _)
  · obtain ⟨d₁, d₂, n₁, n₂, hd, hn, h1, h2⟩ := novikovSuper_exists_of_coeff_mul_ne_zero ht
    have hd1 : d₁ = t.1 := by
      by_contra hc
      exact h1 (by rw [NovikovSeries.coeff_single_of_ne hc]; rfl)
    have he : energy d₁ + energy d₂ = 0 := by rw [← map_add, hd, map_zero]
    have hd10 : d₁ = 0 := by
      by_contra hc
      linarith [hpos d₁ hc, h0 d₂]
    have hd20 : d₂ = 0 := by
      by_contra hc
      linarith [hpos d₂ hc, h0 d₁]
    have hn2 : n₂ = 0 := by
      have h3 := congrArg Finsupp.degree hn
      rw [map_add, map_zero] at h3
      exact (Finsupp.degree_eq_zero_iff _).mp (by omega)
    obtain ⟨l, hl, hprod⟩ := exists_list_sortedProd t.2
    rw [hprod V, hd20, hn2] at h2
    have h3 := novikovSuper_length_le hpos V hV (ε := 1) (C := 0) one_pos
      (fun β hβ hle => absurd (hpos β hβ) hle.not_gt) l 0 0 (by rw [map_zero]) h2
    rw [map_zero, map_zero, mul_one, Nat.cast_zero, mul_zero, add_zero] at h3
    have h4 : t.2.degree = 0 := by
      rw [← hl]
      exact Nat.le_zero.mp (by exact_mod_cast h3)
    exact Finset.mem_singleton.mpr (Prod.ext (hd1.symm.trans hd10)
      ((Finsupp.degree_eq_zero_iff _).mp h4))

end HodgeAtoms

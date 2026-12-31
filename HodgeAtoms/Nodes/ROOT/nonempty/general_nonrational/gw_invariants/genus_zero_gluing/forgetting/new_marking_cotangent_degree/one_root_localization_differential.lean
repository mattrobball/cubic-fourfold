module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.one_root_fibre_differential

public section
open Polynomial KaehlerDifferential
namespace HodgeAtoms.Stack
/-- A local chart of a fibre by an open of the affine line detects a generator of
relative differentials by a one-root polynomial that is a unit at the given point. -/
@[blueprint "HodgeAtoms.Stack.oneRootLocalizationDifferential"]
theorem oneRootLocalizationDifferential {A R S : Type*} [CommRing A] [CommRing R]
    [CommRing S] [Nontrivial S] [Algebra A R] [IsLocalRing R] [Module.Finite R (KaehlerDifferential A R)]
    [Algebra (Polynomial ℂ) S] (M : Submonoid (Polynomial ℂ)) [IsLocalization M S]
    (i : ℂ →+* A) (ε : R →+* ℂ) [IsLocalHom ε]
    (hi : (ε.comp (algebraMap A R)).comp i = RingHom.id ℂ)
    (ρ : R →+* S) [IsLocalHom ρ] (hs : Function.Surjective ρ)
    (hc : (ρ.comp (algebraMap A R)).comp i = (algebraMap (Polynomial ℂ) S).comp C)
    (b : A) (hk : RingHom.ker ρ = Ideal.span {algebraMap A R b})
    (h : R) (hu : IsUnit h) (q : Polynomial ℂ) (a : ℂ)
    (ha : ∀ z : ℂ, q.eval z = 0 ↔ z = a)
    (hh : ρ h = algebraMap (Polynomial ℂ) S q) :
    ∀ s : R, ∃ c : R, D A R s = c • D A R h := by
  obtain ⟨y, hy⟩ := hs (algebraMap (Polynomial ℂ) S X)
  have he (P : Polynomial ℂ) :
      ρ (aeval y (P.map i)) = algebraMap (Polynomial ℂ) S P := by
    rw [aeval_def, hom_eval₂, eval₂_map, hc, hy, ← hom_eval₂, eval₂_C_X]
  have lift (s t : R) (e : ρ s = ρ t) : ∃ u : R, s = t + algebraMap A R b * u := by
    have hm : s - t ∈ RingHom.ker ρ := by rw [RingHom.mem_ker, map_sub, e, sub_self]
    rw [hk, Ideal.mem_span_singleton] at hm
    obtain ⟨u, hu'⟩ := hm
    exact ⟨u, by rw [← hu', add_sub_cancel]⟩
  have hb : algebraMap A R b ∈ RingHom.ker ρ := hk.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hb' : algebraMap A R b ∈ IsLocalRing.maximalIdeal R :=
    fun u => (u.map ρ).ne_zero hb
  obtain ⟨t, ht⟩ := lift h _ (hh.trans (he q).symm)
  have hne : q.eval (ε y) ≠ 0 := by
    have hε := (hu.map ε).ne_zero
    have eb : ε (algebraMap A R b) = 0 := by
      by_contra hn
      exact hb' (isUnit_of_map_unit ε _ (isUnit_iff_ne_zero.mpr hn))
    rw [ht, map_add, map_mul, eb, zero_mul, add_zero, aeval_def, hom_eval₂, eval₂_map,
      hi, eval₂_id] at hε
    exact hε
  have hd : 0 < q.natDegree := by
    by_contra! hz
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    have z := (ha a).mpr rfl
    rw [eq, eval_C] at z
    exact hne (by rw [eq, eval_C, z])
  apply oneRootFibreDifferential i ε hi b hb' y h _ q a hd (fun z => (ha z).mp)
    (fun e => hne ((ha _).mpr e)) ⟨t, ht⟩
  intro s
  obtain ⟨⟨P, Q⟩, e⟩ := IsLocalization.surj M (ρ s)
  obtain ⟨u, hu'⟩ := lift (aeval y (Q.val.map i) * s) (aeval y (P.map i)) (by
    rw [map_mul, he, he, mul_comm]
    exact e)
  refine ⟨P.map i, Q.val.map i, u, isUnit_of_map_unit ρ _ ?_, hu'⟩
  rw [he]
  exact IsLocalization.map_units S Q
end HodgeAtoms.Stack

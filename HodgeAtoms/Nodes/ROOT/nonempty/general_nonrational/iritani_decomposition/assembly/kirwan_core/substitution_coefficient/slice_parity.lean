module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.slice_series
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic

/-!
The parity of the coefficients of the slice series obtained by substitution: if every nonzero
bulk coefficient of an element has odd bulk monomial part of cardinality congruent to `b`, then
every nonzero slice coefficient has odd degree congruent to `b`.
-/

public noncomputable section

set_option quotPrecheck false

open scoped BigOperators TensorProduct DirectSum
open TauCeti

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

/-- The parity of a nonzero coefficient of the slice series is the parity of the odd bulk part of
the corresponding bulk coefficient. -/
theorem coneBulkSliceSeries_parity
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (e : M →+ ℝ)
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hp : ∀ i, p i = (d (τ i) : ZMod 2))
    {A : Type} [CommRing A] (j : S →+* A)
    (ρ : coneBulkCompletedAlgebra data →+* 𝒮(p,e,A))
    (hρ : ∀ y β n, OddSquarefree p n →
      ((ρ y).coeff β).coeff n = j (coneBulkCoefficient data β Mon[d,τ,n] y))
    (y : coneBulkCompletedAlgebra data) (b : ZMod 2)
    (hy : ∀ β ν, coneBulkCoefficient data β ν y ≠ 0 → ((ν.2.card : ℕ) : ZMod 2) = b) :
    ∀ β n, ((ρ y).coeff β).coeff n ≠ 0 → (TauCeti.oddDegree p n : ZMod 2) = b := by
  classical
  intro β n hne
  have hnOS : OddSquarefree p n := by
    by_contra h
    exact hne (((ρ y).coeff β).coeff_eq_zero_of_not_oddSquarefree (J := n) h)
  have hcoe : j (coneBulkCoefficient data β Mon[d,τ,n] y) ≠ 0 := by
    rw [← hρ y β n hnOS]
    exact hne
  have hcoeff_ne : coneBulkCoefficient data β Mon[d,τ,n] y ≠ 0 := by
    intro h0
    apply hcoe
    rw [h0, map_zero]
  have hb : (((Mon[d,τ,n]).2.card : ℕ) : ZMod 2) = b :=
    hy β (Mon[d,τ,n]) hcoeff_ne
  have hodd : ∀ i : K, p i = 1 → Odd (d (τ i)) := fun i hi =>
    ZMod.natCast_eq_one_iff_odd.mp (by rw [← hp i]; exact hi)
  have hs : (Mon[d,τ,n]).2 = (n.support.filter (fun i => p i = 1)).attach.map
      ⟨fun i => ⟨τ i.1, hodd i.1 (Finset.mem_filter.mp i.2).2⟩, fun i j h =>
        Subtype.ext (τ.injective (congrArg Subtype.val h))⟩ := by
    ext ⟨j, hj⟩
    constructor
    · intro hγ
      rw [Finset.mem_subtype, Finsupp.support_mapDomain_embedding] at hγ
      obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp hγ
      subst hij
      have hp_i : p i = 1 := by
        rw [hp i, ZMod.natCast_eq_one_iff_odd]
        exact hj
      exact Finset.mem_map.mpr
        ⟨⟨i, Finset.mem_filter.mpr ⟨hi, hp_i⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro hγ
      rw [Finset.mem_map] at hγ
      obtain ⟨i, _, hij⟩ := hγ
      have h2 : τ i.1 = j := congrArg Subtype.val hij
      have hi_supp : i.1 ∈ n.support := (Finset.mem_filter.mp i.2).1
      rw [Finset.mem_subtype, Finsupp.support_mapDomain_embedding, Finset.mem_map]
      exact ⟨i.1, hi_supp, h2⟩
  have hcard2 : (Mon[d,τ,n]).2.card = (n.support.filter (fun i => p i = 1)).card := by
    rw [hs, Finset.card_map, Finset.card_attach]
  have hsum_eq : n.sum (fun i k => if p i = 1 then k else 0) =
      ∑ i ∈ n.support, if p i = 1 then 1 else 0 := by
    rw [Finsupp.sum_of_support_subset n le_rfl _ (fun i _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hpi : p i = 1
    · rw [ite_eq_left hpi, ite_eq_left hpi]
      have hle : n i ≤ 1 := oddSquarefree_iff.mp hnOS i hpi
      have hne0 : n i ≠ 0 := Finsupp.mem_support_iff.mp hi
      omega
    · rw [ite_eq_right hpi, ite_eq_right hpi]
  have hfilter_card : (∑ i ∈ n.support, if p i = 1 then (1 : ℕ) else 0) =
      (n.support.filter (fun i => p i = 1)).card := by
    rw [Finset.card_filter]
  have hodddeg : TauCeti.oddDegree p n = (n.support.filter (fun i => p i = 1)).card := by
    rw [TauCeti.oddDegree_apply, hsum_eq, hfilter_card]
  have hcard : (Mon[d,τ,n]).2.card = TauCeti.oddDegree p n :=
    hcard2.trans hodddeg.symm
  rw [← hcard]
  exact hb

end HodgeAtoms

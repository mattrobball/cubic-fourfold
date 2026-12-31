module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.graded_novikov_bulk.action.coefficient.basic.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic

/-!
The sign comparison for the substitution of the slice variables into the completed cone-bulk ring:
the odd monomial sign of the two slices of an odd-squarefree decomposition equals the Koszul
exponent sign of the decomposition, because the slice indices map increasingly into the bulk
variables.
-/

public noncomputable section

set_option quotPrecheck false

open TauCeti

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "Idx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

/-- The odd monomials of the two slices of an odd-squarefree monomial sign-match the Koszul
exponent of the two slices. -/
theorem oddMonomialSign_sliceMon
    {K : Type} [LinearOrder K] {d : {a : ℕ // 0 < a} → ℕ}
    {τ : K ↪ {a : ℕ // 0 < a}} (hτ : StrictMono τ)
    {p : K → ZMod 2} (hp : ∀ i, p i = (d (τ i) : ZMod 2))
    {n : K →₀ ℕ} (hn : OddSquarefree p n) {a b : K →₀ ℕ} (hab : a + b = n) :
    oddMonomialSign d (Mon[d,τ,a]).2 (Mon[d,τ,b]).2 = (-1 : ℤ) ^ koszulExponent p a b := by
  classical
  have ha_le : a ≤ n := Finsupp.le_def.mpr fun i => by
    rw [← hab]; exact Nat.le_add_right (a i) (b i)
  have hb_le : b ≤ n := Finsupp.le_def.mpr fun i => by
    rw [← hab]; exact Nat.le_add_left (b i) (a i)
  have ha1 : ∀ i ∈ a.support, p i = 1 → a i = 1 := fun i hi hi1 => by
    have h1 := oddSquarefree_iff.mp hn i hi1
    have h2 := ha_le i
    have h3 : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  have hb1 : ∀ i ∈ b.support, p i = 1 → b i = 1 := fun i hi hi1 => by
    have h1 := oddSquarefree_iff.mp hn i hi1
    have h2 := hb_le i
    have h3 : b i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  have hodd : ∀ i : K, p i = 1 → Odd (d (τ i)) := fun i hi =>
    ZMod.natCast_eq_one_iff_odd.mp (by rw [← hp i]; exact hi)
  have hL : TauCeti.koszulExponent (fun _ : OddIdx[d] => (1 : ZMod 2))
      (Finsupp.indicator (Mon[d,τ,a]).2 fun _ _ => 1)
      (Finsupp.indicator (Mon[d,τ,b]).2 fun _ _ => 1) =
      ∑ γ ∈ (Mon[d,τ,a]).2, ∑ η ∈ (Mon[d,τ,b]).2, if η < γ then 1 else 0 := by
    rw [TauCeti.koszulExponent_apply,
      Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _
        (fun i _ => Finset.sum_eq_zero fun η' _ => by simp)]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [Finsupp.indicator_of_mem hγ,
      Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _
        (fun i _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun η hη => ?_
    rw [Finsupp.indicator_of_mem hη]
    simp
  have hGzero : ∀ (γ : K), ¬ p γ = 1 → ∀ m : ℕ,
      (b.sum fun η n' => if η < γ ∧ p γ = 1 ∧ p η = 1 then n' * m else 0) = 0 := by
    intro γ hγ m
    apply Finset.sum_eq_zero
    intro η _
    simp only [hγ, false_and, and_false, ite_false]
  have hinner : ∀ (γ : K), p γ = 1 →
      b.sum (fun η n' => if η < γ ∧ p γ = 1 ∧ p η = 1 then n' * 1 else 0) =
        ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then 1 else 0 := by
    intro γ hpγ
    calc b.sum (fun η n' => if η < γ ∧ p γ = 1 ∧ p η = 1 then n' * 1 else 0)
        = ∑ η ∈ b.support, (if η < γ ∧ p γ = 1 ∧ p η = 1 then b η * 1 else 0) :=
          Finsupp.sum_of_support_subset b le_rfl _ (fun i _ => by split_ifs <;> simp)
      _ = ∑ η ∈ b.support.filter (fun i => p i = 1),
            (if η < γ ∧ p γ = 1 ∧ p η = 1 then b η * 1 else 0) :=
          (Finset.sum_filter_of_ne (s := b.support) (p := fun i => p i = 1)
            (f := fun η => if η < γ ∧ p γ = 1 ∧ p η = 1 then b η * 1 else 0)
            (by
              intro η _ hη
              by_contra hne
              exact hη (by simp [hne]))).symm
      _ = ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then 1 else 0 := by
          refine Finset.sum_congr rfl fun η hη => ?_
          rw [hpγ, (Finset.mem_filter.mp hη).2,
            hb1 η (Finset.mem_filter.mp hη).1 (Finset.mem_filter.mp hη).2]
          simp
  have hR : TauCeti.koszulExponent p a b =
      ∑ γ ∈ a.support.filter (fun i => p i = 1),
        ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then 1 else 0 := by
    calc TauCeti.koszulExponent p a b
        = ∑ γ ∈ a.support,
            b.sum (fun η n' => if η < γ ∧ p γ = 1 ∧ p η = 1 then n' * a γ else 0) := by
          rw [TauCeti.koszulExponent_apply]
          exact Finsupp.sum_of_support_subset a le_rfl _
            (fun i _ => Finset.sum_eq_zero fun η' _ => by simp)
      _ = ∑ γ ∈ a.support.filter (fun i => p i = 1),
            b.sum (fun η n' => if η < γ ∧ p γ = 1 ∧ p η = 1 then n' * a γ else 0) :=
          (Finset.sum_filter_of_ne (s := a.support) (p := fun i => p i = 1)
            (f := fun γ =>
              b.sum fun η n' => if η < γ ∧ p γ = 1 ∧ p η = 1 then n' * a γ else 0)
            (by
              intro γ _ hγ
              by_contra hne
              exact hγ (hGzero γ hne (a γ)))).symm
      _ = ∑ γ ∈ a.support.filter (fun i => p i = 1),
            ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then 1 else 0 := by
          refine Finset.sum_congr rfl fun γ hγ => ?_
          rw [ha1 γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2]
          exact hinner γ (Finset.mem_filter.mp hγ).2
  have hs : (Mon[d,τ,a]).2 = (a.support.filter (fun i => p i = 1)).attach.map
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
      have hi_supp : i.1 ∈ a.support := (Finset.mem_filter.mp i.2).1
      rw [Finset.mem_subtype, Finsupp.support_mapDomain_embedding, Finset.mem_map]
      exact ⟨i.1, hi_supp, h2⟩
  have ht : (Mon[d,τ,b]).2 = (b.support.filter (fun i => p i = 1)).attach.map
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
      have hi_supp : i.1 ∈ b.support := (Finset.mem_filter.mp i.2).1
      rw [Finset.mem_subtype, Finsupp.support_mapDomain_embedding, Finset.mem_map]
      exact ⟨i.1, hi_supp, h2⟩
  have hS : @Eq ℕ
      (∑ γ ∈ (Mon[d,τ,a]).2, ∑ η ∈ (Mon[d,τ,b]).2, if η < γ then (1 : ℕ) else 0)
      (∑ γ ∈ a.support.filter (fun i => p i = 1),
        ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then (1 : ℕ) else 0) := by
    rw [hs, ht]
    simp only [Finset.sum_map]
    rw [← Finset.sum_attach (a.support.filter (fun i => p i = 1))
      (fun γ => ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_attach (b.support.filter (fun i => p i = 1))
      (fun η => if η < (↑x : K) then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hlt : (⟨τ (↑y : K), hodd y.1 (Finset.mem_filter.mp y.2).2⟩ : OddIdx[d]) <
        ⟨τ (↑x : K), hodd x.1 (Finset.mem_filter.mp x.2).2⟩ ↔ (↑y : K) < ↑x := by
      rw [Subtype.mk_lt_mk, hτ.lt_iff_lt]
    exact if_congr hlt rfl rfl
  calc oddMonomialSign d (Mon[d,τ,a]).2 (Mon[d,τ,b]).2
      = (-1 : ℤ) ^ TauCeti.koszulExponent (fun _ : OddIdx[d] => (1 : ZMod 2))
          (Finsupp.indicator (Mon[d,τ,a]).2 fun _ _ => 1)
          (Finsupp.indicator (Mon[d,τ,b]).2 fun _ _ => 1) := oddMonomialSign_def _ _ _
    _ = (-1 : ℤ) ^ (∑ γ ∈ (Mon[d,τ,a]).2, ∑ η ∈ (Mon[d,τ,b]).2, if η < γ then 1 else 0) :=
          congrArg _ hL
    _ = (-1 : ℤ) ^ (∑ γ ∈ a.support.filter (fun i => p i = 1),
          ∑ η ∈ b.support.filter (fun i => p i = 1), if η < γ then 1 else 0) :=
          congrArg _ hS
    _ = (-1 : ℤ) ^ koszulExponent p a b := congrArg _ hR.symm
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.cone_bulk_zero_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_rows_abstract

public section

open scoped DirectSum BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings

private theorem hcompat_of_finite
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {wt : QW →+ ℝ}
    {MY : Type} [AddCommMonoid MY] (emb : MY →+ Amb) (energy : MY →+ ℝ)
    (hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite) :
    ∀ E : ℝ, ∃ C : ℝ, ∀ (β : MY) (c : QW),
      (c : Amb) = emb β → energy β < E → wt c ≤ C := by
  intro E
  classical
  let g_wt : MY → ℝ := fun β =>
    if h : ∃ c : QW, (c : Amb) = emb β then wt h.choose else 0
  refine ⟨∑ β ∈ (hfin E).toFinset, |g_wt β|, fun β c hc hE => ?_⟩
  have hmem : β ∈ (hfin E).toFinset := (hfin E).mem_toFinset.mpr hE.le
  have hex : ∃ c' : QW, (c' : Amb) = emb β := ⟨c, hc⟩
  have hceq : hex.choose = c := Subtype.ext (hex.choose_spec.trans hc.symm)
  have hg : g_wt β = wt c := by simp only [g_wt, dite_eq_left_of_eq_true (eq_true hex), hceq]
  calc wt c = g_wt β := hg.symm
    _ ≤ |g_wt β| := le_abs_self _
    _ ≤ ∑ β' ∈ (hfin E).toFinset, |g_wt β'| :=
      Finset.single_le_sum (f := fun β' => |g_wt β'|) (fun _ _ => abs_nonneg _) hmem

section

attribute [local irreducible] coneBulkCoefficient coneBulkZeroRestriction

set_option cleanup.letToHave false in
/-- From a cone–bulk completion over a graded `ℂ`-algebra `(S₀, GS)` equipped with coefficient
maps `lc` and a ring homomorphism `φ : S₀ →+* LaurentSeries ℂ`, an injective curve-class
embedding `emb : MY →+ Amb`, finite energy sublevels on `MY`, a bijective Hodge Jacobian over
`S₀`, and degree-0 zero restrictions for the divisor coordinates, extract the Novikov images
`τS i ∈ (ℂ((T))[[MY]])[[V]]`, the complex divisor constant terms `a_div`, and linear
independence of the base Jacobian rows over `ℂ((T))`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.novikov_image_base_rows"]
theorem novikovImageBaseRows
    {S₀ : Type} [instS₀ : CommRing S₀] [instAlgS₀ : Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ) (hm₀ : 0 < m₀) (degA : ℤ) (hdegA : degA ≠ 0)
    (hzero : ∀ (w k : ℤ) (y : S₀), y ∈ GS w → w ≠ k * degA → lc k y = 0)
    (hbdd : ∀ (w : ℤ) (y : S₀), y ∈ GS w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    (φ : S₀ →+* LaurentSeries ℂ)
    (hφ : ∀ (y : S₀) (n : ℤ), (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    {Amb : Type} [instAmb : AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    {MY : Type} [instMY : AddCommMonoid MY] (emb : MY →+ Amb) (hemb : Function.Injective emb)
    (energy : MY →+ ℝ) (hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite)
    {J JX JZ : Type} {m_center : ℕ}
    (SYt : Finset J) (SY : Finset JX) (SZ : Finset JZ)
    (jYt : J → {a : ℕ // 0 < a}) (heven_SYt : ∀ α : SYt, Even (d (jYt α)))
    (m s : ℕ) (hms : m ≤ s) (idxY : Fin (s + 1) ≃ SY)
    (V : Type) [instV : Fintype V] (idxYt : V ≃ SYt)
    (x_out : (SY ⊕ (Fin m_center × SZ)) → degreewiseBulkCoordinateCompletion (ConeBulkCompletionData.quotientData data))
    (fHRD : (SY ⊕ (Fin m_center × SZ)) →
      MvPowerSeries SYt (TauCeti.NovikovSeries S₀ QW wt))
    (hf_coeff : ∀ i I q,
      (MvPowerSeries.coeff I (fHRD i)).coeff q =
        coneBulkCoefficient data q
          (I.mapDomain (fun α : SYt =>
            (⟨jYt α, heven_SYt α⟩ : {k : {n : ℕ // 0 < n} // Even (d k)})), ∅) (x_out i))
    (hJac_bij : Function.Bijective
      (fun v : SYt → S₀ => fun i : SY ⊕ (Fin m_center × SZ) =>
        ∑ α : SYt, (MvPowerSeries.coeff (Finsupp.single α 1) (fHRD i)).coeff 0 * v α))
    (hdiv_deg0 : ∀ j : Fin m,
      coneBulkZeroRestriction data (x_out (Sum.inl (idxY ⟨j.1 + 1, by omega⟩))) ∈ GS 0) :
    let K := LaurentSeries ℂ
    let B := TauCeti.NovikovSeries K MY energy
    let S := MvPowerSeries V B
    let heven : ∀ α : V, Even (d (jYt (idxYt α).1)) := fun α => heven_SYt (idxYt α)
    ∃ (τS : Fin (s + 1) → S) (a_div : Fin m → ℂ),
      (∀ i : Fin (s + 1),
        IsNovikovImage data lc m₀ emb energy (fun α => jYt (idxYt α).1) heven
          (x_out (Sum.inl (idxY i))) (τS i)) ∧
      (∀ j : Fin m,
        (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
          algebraMap ℂ K (a_div j)) ∧
      LinearIndependent K (fun i : Fin (s + 1) => fun α : V =>
        (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0) :=
  novikovImageBaseRows_abstract (R := ℂ) (GS := GS)
    (G := S₀ →ₗ[ℂ] ℂ) lc m₀ degA hdegA hzero φ hφ energy
    (F := degreewiseBulkCoordinateCompletion (ConeBulkCompletionData.quotientData data) →ₗ[ℂ] S₀)
    (coneBulkCoefficient data) (coneBulkZeroRestriction data)
    (coneBulkCoefficient_zero_eq_zeroRestriction data)
    SYt SY SZ m s hms idxY V idxYt
    (fun α : SYt => (⟨jYt α, heven_SYt α⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}))
    (fun α : V => ⟨jYt (idxYt α).1, heven_SYt (idxYt α)⟩)
    (fun _ => rfl) x_out fHRD hf_coeff hJac_bij hdiv_deg0
    (fun i => IsNovikovImage data lc m₀ emb energy
      (fun α => jYt (idxYt α).1) (fun α => heven_SYt (idxYt α)) (x_out (Sum.inl (idxY i))))
    (fun i => isNovikovImage_exists data lc m₀ hbdd emb hemb energy
      (hcompat_of_finite emb energy hfin)
      (fun α => jYt (idxYt α).1) (fun α => heven_SYt (idxYt α))
      (x_out (Sum.inl (idxY i))))
    (fun _ _ h I n => IsNovikovImage.coeff_curve_zero h I n)

end

end HodgeAtoms

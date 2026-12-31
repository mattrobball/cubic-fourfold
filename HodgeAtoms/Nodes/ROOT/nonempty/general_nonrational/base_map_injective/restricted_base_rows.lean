module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.novikov_image_base_rows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.restricted_decomposition.api

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Independent base rows from a Hodge-restricted decomposition. The first coordinates of the
restricted decomposition have Novikov images; the divisor images have complex constant terms, and
the matrix of linear bulk coefficients of all these images at curve class zero has independent
rows. -/
theorem IsHodgeRestrictedDecomposition.exists_novikov_images
    {T L V₀ VX VZ : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [CommRing L] [Algebra ℂ L]
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : QW → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T QW d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : QW →+ ℤ} {wt : QW →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL QW degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {mc : ℕ}
    {c : Module.Basis J ℂ V₀} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {SV : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin mc → JZ → T}
    {Ψ : V₀ ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin mc → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ SV SX SZ jb σ₀ τc ςc Ψ)
    (lc : ℤ → L →ₗ[ℂ] ℂ) (m₀ : ℕ) (hm₀ : 0 < m₀) (degA : ℤ) (hdegA : degA ≠ 0)
    (hzero : ∀ (w k : ℤ) (y : L), y ∈ gradeL w → w ≠ k * degA → lc k y = 0)
    (hbdd : ∀ (w : ℤ) (y : L), y ∈ gradeL w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    (φ : L →+* LaurentSeries ℂ)
    (hφ : ∀ (y : L) (n : ℤ), (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    {MY : Type} [AddCommMonoid MY] (emb : MY →+ Amb) (hemb : Function.Injective emb)
    (energy : MY →+ ℝ) (hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite)
    (m s : ℕ) (hms : m ≤ s) (idxX : Fin (s + 1) ≃ SX)
    (V : Type) [Fintype V] (idxV : V ≃ SV)
    (hdiv : ∀ j : Fin m,
      coneBulkZeroRestriction data (e (σ₀ (τc (idxX ⟨j.1 + 1, by omega⟩).1))) ∈ gradeL 0) :
    ∃ (heven : ∀ α : V, Even (d (jb (idxV α).1)))
      (τS : Fin (s + 1) → MvPowerSeries V (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
      (a_div : Fin m → ℂ),
      (∀ i : Fin (s + 1),
        IsNovikovImage data lc m₀ emb energy (fun α => jb (idxV α).1) heven
          (e (σ₀ (τc (idxX i).1))) (τS i)) ∧
      (∀ j : Fin m,
        (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
          algebraMap ℂ (LaurentSeries ℂ) (a_div j)) ∧
      LinearIndependent (LaurentSeries ℂ) (fun i : Fin (s + 1) => fun α : V =>
        (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0) := by
  obtain ⟨heven, f, hf, hbij⟩ := h.exists_hodge_series_and_jacobian
  obtain ⟨τS, a_div, h1, h2, h3⟩ :=
    novikovImageBaseRows lc m₀ hm₀ degA hdegA hzero hbdd φ hφ data emb hemb energy hfin SV SX SZ
      jb heven m s hms idxX V idxV
      (fun u => e (σ₀ (Sum.elim (fun i : SX => τc i.1) (fun p => ςc p.1 p.2.1) u))) f hf hbij hdiv
  exact ⟨fun α => heven (idxV α), τS, a_div, h1, h2, h3⟩

end HodgeAtoms

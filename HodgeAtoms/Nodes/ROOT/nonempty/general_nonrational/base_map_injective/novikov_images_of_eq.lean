module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.restricted_base_rows

public section

open scoped TensorProduct Classical
open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The Novikov images and independent base rows of `exists_novikov_images`, for an algebra `A`
that is equal to the completed cone-and-bulk algebra with Laurent coefficients. The comparison
isomorphism is the one given by the equality. -/
theorem exists_novikov_images_of_eq
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {Amb : Type} [AddCommMonoid Amb] (QW : AddSubmonoid Amb)
    (degC : QW →+ ℤ) (wt : QW →+ ℝ) (d : {k : ℕ // 0 < k} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 QW inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 QW inferInstance degC wt d data)
    [TopologicalSpace A]
    {z a : A} {Q : QW → A} {b : {k : ℕ // 0 < k} → A}
    (ops : LaurentConeBulkOperators A QW d z a Q b)
    {V₀ VX VZ : Type}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {mc : ℕ}
    (c : Module.Basis J ℂ V₀) (cX : Module.Basis JX ℂ VX) (cZ : Module.Basis JZ ℂ VZ)
    (SV : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (jb : J → {k : ℕ // 0 < k}) (σ₀ : A →ₐ[ℂ] A)
    (τc : JX → A) (ςc : Fin mc → JZ → A)
    (Ψ : V₀ ⊗[ℂ] A ≃ₗ[ℂ] (VX ⊗[ℂ] A) × (Fin mc → VZ ⊗[ℂ] A))
    (h : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      IsHodgeRestrictedDecomposition ops data (eqToIso hA).toAlgEquiv c cX cZ SV SX SZ jb σ₀
        τc ςc Ψ)
    (lc : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ℤ → laur.1 →ₗ[ℂ] ℂ)
    (m₀ : ℕ) (hm₀ : 0 < m₀) (hdegA : degA ≠ 0)
    (hzero : ∀ (w k : ℤ) (y : laur.1), y ∈ laur.2.2.2.1 w → w ≠ k * degA → lc k y = 0)
    (hbdd : ∀ (w : ℤ) (y : laur.1), y ∈ laur.2.2.2.1 w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    (φ : letI : CommRing laur.1 := laur.2.1
      laur.1 →+* LaurentSeries ℂ)
    (hφ : ∀ (y : laur.1) (n : ℤ),
      (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    {MY : Type} [AddCommMonoid MY] (emb : MY →+ Amb) (hemb : Function.Injective emb)
    (energy : MY →+ ℝ) (hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite)
    (m s : ℕ) (hms : m ≤ s) (idxX : Fin (s + 1) ≃ SX)
    (V : Type) [Fintype V] (idxV : V ≃ SV)
    (hdiv : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ∀ j : Fin m, coneBulkZeroRestriction data ((eqToIso hA).toAlgEquiv
        (σ₀ (τc (idxX ⟨j.1 + 1, by omega⟩).1))) ∈ laur.2.2.2.1 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ (heven : ∀ α : V, Even (d (jb (idxV α).1)))
      (τS : Fin (s + 1) → MvPowerSeries V (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
      (a_div : Fin m → ℂ),
      (∀ i : Fin (s + 1),
        IsNovikovImage data lc m₀ emb energy (fun α => jb (idxV α).1) heven
          ((eqToIso hA).toAlgEquiv (σ₀ (τc (idxX i).1))) (τS i)) ∧
      (∀ j : Fin m,
        (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
          algebraMap ℂ (LaurentSeries ℂ) (a_div j)) ∧
      LinearIndependent (LaurentSeries ℂ) (fun i : Fin (s + 1) => fun α : V =>
        (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0) := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  exact h.exists_novikov_images lc m₀ hm₀ degA hdegA hzero hbdd φ hφ emb hemb energy hfin
    m s hms idxX V idxV hdiv

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import all HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient

public noncomputable section

namespace HodgeAtoms

@[blueprint "finite_slice_restriction_coefficient_def"]
theorem finiteSliceRestrictionCoefficient_def
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ)
    (f : (J →₀ ℕ) → M) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient parity c f n =
    (by
      classical
      let support := Finset.univ.biUnion fun α => (c α).support
      let linear (j : J) : TauCeti.SuperMvPowerSeries parity (AlgHom.id ℂ ℂ) :=
        ∑ α, (c α j) • TauCeti.SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α
      exact ∑ m ∈ (support.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
          (fun m => Finsupp.degree m = Finsupp.degree n),
        (((m.support.sort).map fun j => linear j ^ m j).prod).coeff n • f m
    ) := by
  rfl

/-- The signed restriction coefficient at a monomial that is not odd-squarefree
vanishes, since every super power series coefficient there vanishes. -/
@[blueprint "finite_slice_restriction_coefficient_eq_zero_of_not_oddSquarefree"]
theorem finiteSliceRestrictionCoefficient_eq_zero_of_not_oddSquarefree
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (f : (J →₀ ℕ) → M) (n : K →₀ ℕ)
    (hn : ¬ TauCeti.OddSquarefree parity n) :
    finiteSliceRestrictionCoefficient parity c f n = 0 := by
  show (∑ m ∈ ((Finset.univ.biUnion fun α => (c α).support).finsupp
      fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m = Finsupp.degree n),
    (((m.support.sort).map fun j =>
      (∑ α, (c α j) • TauCeti.SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α) ^ m j).prod).coeff n •
      f m) = 0
  apply Finset.sum_eq_zero
  intro m _
  rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn, zero_smul]

/-- If the signed restriction coefficient is nonzero, some summand is nonzero:
there is a master monomial `mu`, supported in the union of the supports of the
slice coordinates `c α`, of the same total degree as `n`, with `f mu ≠ 0`. -/
@[blueprint "finite_slice_restriction_coefficient_exists_term"]
theorem finiteSliceRestrictionCoefficient_exists_term
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (f : (J →₀ ℕ) → M) (n : K →₀ ℕ)
    (h : finiteSliceRestrictionCoefficient parity c f n ≠ 0) :
    ∃ mu : J →₀ ℕ, (∀ j, mu j ≠ 0 →
      j ∈ Finset.univ.biUnion fun α => (c α).support) ∧
      Finsupp.degree mu = Finsupp.degree n ∧ f mu ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  show (∑ m ∈ ((Finset.univ.biUnion fun α => (c α).support).finsupp
      fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m = Finsupp.degree n),
    (((m.support.sort).map fun j =>
      (∑ α, (c α j) • TauCeti.SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α) ^ m j).prod).coeff n •
      f m) = 0
  apply Finset.sum_eq_zero
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_finsupp_iff] at hm
  obtain ⟨⟨hsub, _⟩, hdeg⟩ := hm
  have hf0 : f m = 0 :=
    hcon m (fun j hj => hsub (Finsupp.mem_support_iff.mpr hj)) hdeg
  rw [hf0, smul_zero]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A raw term vanishes at an exponent outside the cone when all its factors are supported in it. -/
private theorem rawTerm_eq_zero_of_not_mem
    {A H D I L J : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [Zero D] [LinearOrder I] [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (C : AddSubmonoid L) (exponent : D → L) (hexp : ∀ d, exponent d ∈ C)
    (character : D → A) (b : Module.Basis I A H) (deg : I → ℕ)
    (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H)
    (τ : L → (J →₀ ℕ) → H) (hτ : ∀ l m, l ∉ C → τ l m = 0)
    (v : L → (J →₀ ℕ) → Polynomial H) (hv : ∀ l m, l ∉ C → v l m = 0)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hl : l ∉ C)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z t = 0 := by
  obtain ⟨d, k, a, w, factors⟩ := t
  rw [ordinaryFourierSolutionRawTerm_def]
  dsimp only
  split_ifs with hg
  · rfl
  · have hsum : exponent d + ((w :: factors.map Prod.snd).map Prod.fst).sum = l := by
      by_contra hne
      exact hg (Or.inl hne)
    by_cases hw : w.1 ∈ C
    · have hex : ∃ x ∈ factors, x.2.1 ∉ C := by
        by_contra hall
        push_neg at hall
        apply hl
        rw [← hsum]
        refine C.add_mem (hexp d) (C.list_sum_mem ?_)
        intro y hy
        simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map,
          Function.comp_apply] at hy
        rcases hy with rfl | ⟨x, hx, rfl⟩
        · exact hw
        · exact hall x hx
      obtain ⟨x, hx, hxC⟩ := hex
      have hprod : (factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        exact ⟨x, hx, by rw [hτ _ _ hxC, map_zero, Finsupp.coe_zero, Pi.zero_apply]⟩
      rw [hprod, mul_zero, mul_zero, zero_smul]
    · rw [hv _ _ hw, Polynomial.coeff_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul,
        mul_zero, zero_smul]

/-- A solution value is supported in every cone that contains the curve exponents and supports the
parameter and the input. -/
@[blueprint "ordinary_fourier_solution_value_support"]
theorem ordinaryFourierSolutionValue_eq_zero_of_not_mem (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ) (C : AddSubmonoid L)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L) (hexp : ∀ d, exponent d ∈ C)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, l ∉ C → τ l m = 0)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l ∉ C → v l m = 0)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hl : l ∉ C) : out l m z = 0 := by
  obtain ⟨B, cor, -, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent
    character τ v out).mp h
  obtain ⟨N, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  rw [(hall N b deg hdeg l m z).2]
  exact (finsum_congr fun t => rawTerm_eq_zero_of_not_mem bulkDegree C exponent hexp character b deg
    B cor τ hτ v hv l m z hl t).trans finsum_zero

end HodgeAtoms

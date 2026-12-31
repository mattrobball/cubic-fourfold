module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import Mathlib.Basic.Complex.Basic

public section

open MvPolynomial

namespace HodgeAtoms

-- There is no global `Fintype` instance on the exponent vectors, so the statement assumes one.
set_option linter.concreteInstances false in
/-- The cubic monomials in six variables form a linear family whose members are all the
homogeneous cubics, with the coordinates of the monomial basis as parameters. -/
@[blueprint "nl_cubic_monomial_family"]
theorem exists_monomialFamily [Fintype {d : Fin 6 →₀ ℕ // d.degree = 3}] :
    ∃ P : {d : Fin 6 →₀ ℕ // d.degree = 3} → MvPolynomial (Fin 6) ℂ,
      (∀ j, (P j).IsHomogeneous (2 + 1)) ∧
      (∀ a : {d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ, ∑ j, a j • P j =
        (((TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).equivFun.symm a : _) :
          MvPolynomial (Fin 6) ℂ)) ∧
      (∀ G : MvPolynomial (Fin 6) ℂ, G.IsHomogeneous (2 + 1) →
        ∃ D : {d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ, ∑ j, D j • P j = G) := by
  set B := TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3 with hB
  have hsum (a : {d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ) :
      ∑ j, a j • (B j : MvPolynomial (Fin 6) ℂ) =
        ((B.equivFun.symm a : _) : MvPolynomial (Fin 6) ℂ) := by
    rw [B.equivFun_symm_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ => (Submodule.coe_smul _ _).symm
  refine ⟨fun j => (B j : MvPolynomial (Fin 6) ℂ), fun j => ?_, hsum, fun G hG => ?_⟩
  · exact (mem_homogeneousSubmodule 3 _).1 (B j).2
  · refine ⟨B.equivFun ⟨G, (mem_homogeneousSubmodule 3 G).2 hG⟩, (hsum _).trans ?_⟩
    rw [LinearEquiv.symm_apply_apply]

end HodgeAtoms

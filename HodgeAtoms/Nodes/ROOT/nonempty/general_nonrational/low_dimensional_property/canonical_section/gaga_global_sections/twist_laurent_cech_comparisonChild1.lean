module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The degree bookkeeping of a Laurent monomial `x^e` of total degree `a`: the positive part
`∑ max(e_i,0)` equals the negative part `∑ max(-e_i,0)` plus `a`. -/
theorem projLaurentMonomialSection_hdeg {N : ℕ} {a : ℤ} (e : Fin (N + 1) → ℤ)
    (he : ∑ i, e i = a) :
    ((∑ i, (e i).toNat : ℕ) : ℤ) = ((∑ i, (-e i).toNat : ℕ) : ℤ) + a := by
  push_cast
  rw [← he, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

/-- An open `W` of `ℙ^N` lying in `D₊(x_i)` for every `i` with `e i < 0` lies in the basic open
of the denominator `∏ x_i^{max(-e_i,0)}`. -/
theorem projLaurentMonomialSection_le_basicOpen_den {N : ℕ} (e : Fin (N + 1) → ℤ)
    (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens)
    (hW : ∀ i, e i < 0 →
      W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) :
    W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
      (∏ i, MvPolynomial.X i ^ (-e i).toNat) := by
  classical
  intro y hy
  have : y.asHomogeneousIdeal.toIdeal.IsPrime := y.isPrime
  exact Submonoid.prod_mem y.asHomogeneousIdeal.toIdeal.primeCompl fun i _ => by
    by_cases hi : e i < 0
    · exact pow_mem (show MvPolynomial.X i ∉ y.asHomogeneousIdeal from hW i hi hy) _
    · rw [show (-e i).toNat = 0 by omega, pow_zero]
      exact y.asHomogeneousIdeal.toIdeal.primeCompl.one_mem

/-- The homogeneous Laurent monomial section of `O(a)` on `ℙ^N_ℂ = Proj ℂ[x₀,…,x_N]`.
Let `e : Fin (N + 1) → ℤ` be an exponent vector of total degree `∑ i, e i = a`, and let `W` be an
open subset of `ℙ^N_ℂ` contained in the coordinate chart `D₊(x_i)` for every `i` with `e i < 0`.
For `c : ℂ`, the section `c · x^e` of the local-fraction sheaf `O(a)` over `W` is the function
`y ↦ c · ∏ x_i^{max(e_i,0)} / ∏ x_i^{max(-e_i,0)} ∈ ℂ[x₀,…,x_N]_y`, which is a fraction with
homogeneous numerator of degree `∑ max(e_i,0)` and homogeneous denominator of degree
`∑ max(-e_i,0)`, nonvanishing on `W`. The map `c ↦ c · x^e` is additive. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_laurent_cech_comparisonChild1"]
def projLaurentMonomialSection (N : ℕ) (a : ℤ) (e : Fin (N + 1) → ℤ) (he : ∑ i, e i = a)
    (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens)
    (hW : ∀ i, e i < 0 →
      W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) :
    ℂ →+ (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) a).val.obj
      (op W) where
  toFun c := Proj.twistingSheaf.const (projLaurentMonomialSection_hdeg e he)
    (c • ∏ i, MvPolynomial.X i ^ (e i).toNat) (∏ i, MvPolynomial.X i ^ (-e i).toNat)
    (Submodule.smul_mem _ c
      (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _))
    (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _)
    W (projLaurentMonomialSection_le_basicOpen_den e W hW)
  map_zero' := by simp only [zero_smul]; exact Proj.twistingSheaf.const_zero _ _ _ _ _
  map_add' c c' := by
    simp only [add_smul]; exact (Proj.twistingSheaf.const_add _ _ _ _ _ _ _ _).symm

end HodgeAtoms

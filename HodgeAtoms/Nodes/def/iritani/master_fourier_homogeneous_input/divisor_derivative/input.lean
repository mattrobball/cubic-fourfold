module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul

public noncomputable section

namespace HodgeAtoms

open scoped Classical in
/-- The input of the derivative along a curve direction: at `(d, m)` it is `c d` times the
loop-shifted input `p d m`, plus the signed convolution of `p` with the products `q i` of the
direction with the basis sections. It is zero at monomials that repeat an odd coordinate. -/
def divisorDerivativeInput {A D J I : Type*} [CommRing A]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (theta : J → ℤ) (c : D → A)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) :
    D → (J →₀ ℕ) → ((I × ℕ) →₀ A) :=
  fun d m =>
    if ∃ j, Odd (theta j) ∧ 1 < m j then 0 else
    c d • (p d m).mapDomain (fun u : I × ℕ => (u.1, u.2 + 1)) +
    ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
      ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) •
        (p ds.1 ns.1).sum fun term a =>
          (a • q term.1 ds.2 ns.2).mapDomain (fun u : I × ℕ => (u.1, u.2 + term.2))

end HodgeAtoms

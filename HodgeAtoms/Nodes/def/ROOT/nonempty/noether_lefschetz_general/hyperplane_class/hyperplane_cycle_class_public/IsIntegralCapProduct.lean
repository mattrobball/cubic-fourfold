module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.Topology.VectorBundle.Thom.Class
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.TopologicalSimplex


/-!
# The cycle class of a hyperplane section of a smooth cubic fourfold

Let `X = V(F) ⊆ P^5_C` be a smooth cubic hypersurface, `T = X(C)` its complex points (a compact
complex manifold of dimension `4`, HodgeConjecture's `ComplexPoint`), and `H = V(ℓ)` a hyperplane,
`ℓ = ∑ a_j x_j`, not containing `X`. On the chart `X ∩ D₊(x_j)` the restricted linear section of
`L = O(1)|_X` is the regular function `ℓ / x_j`. The common zero set `Z(a)` of these functions is
defined for every `a` (`restrictedLinearSectionZeroLocus`); under the hypothesis that `H` does not
contain `X` it is the support `|D| = (X ∩ H)(C)` of the zero divisor of the section.

* `IsHyperplaneDivisorFundamentalClass`: a class `c ∈ H_6(|D|; ℤ)` is the fundamental class of the
  analytic divisor cycle of the section when, at every point `z` near which the section is
  `u · w^m` for a holomorphic chart `(w, w_1, w_2, w_3)` of `T` and a nowhere-zero holomorphic `u`,
  the local value of `c` in `H_6(|D|, |D| ∖ {z}; ℤ)` is `m` times the complex orientation class of
  the chart `(w_1, w_2, w_3)` of `|D|`. These are the regular points of `|D|`, and `m` is the
  vanishing multiplicity of the section along the component through `z`.
* `cochainModelComparison ℤ`: HodgeConjecture's `H^k(T; ℤ)` (where the integral first Chern
  class lives) identified with Tau Ceti's `TopCat.singularCohomology` over `ℤ`.
* `IsIntegralCapProduct`: Tau Ceti's cap product `TopCat.singularCap` of an integral cohomology
  class with a homology class (front-face/back-face formula `φ ⌢ σ = φ(σ|[0..p]) σ|[p..p+q]`).
* The main theorem: the fundamental class `[D]` exists and is unique, `c_1(L) ⌢ [T] = [D]` in
  `H_6(T; ℤ)` (so `c_1(L)` is the Poincaré dual of `[D]`), and every Poincaré dual of `[D]` has the
  same rational image as `c_1(L)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Bundle MonoidalCategory
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules (as in
-- `singularCoefficientChange` and the cup product at `k = ℤ`); Mathlib's
-- `ModuleCat.instMonoidalLinear` then gives the monoidal linearity the cap product needs.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

-- Mathlib's grading of `MvPolynomial` by total degree, as in `restricted_serre_bundle`.
attribute [local instance] MvPolynomial.gradedAlgebra




/-- The integral cap product `κ ⌢ c = d` of `κ ∈ H^p(T; ℤ)` and `c ∈ H_{p+q}(T; ℤ)`: Tau Ceti's
singular cap product `TopCat.singularCap` with integral coefficients (unit pairings
`ℤ ⊗ ℤ → ℤ`), which on representatives is `φ ⌢ σ = φ(σ|[0..p]) • σ|[p..p+q]` (front `p`-face
and back `q`-face), sends `c` to `d`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.integral_cap_product"]
def IsIntegralCapProduct (T : TopCat.{0}) (p q : ℕ)
    (κ : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p)
    (c : Homology ℤ T (p + q)) (d : Homology ℤ T q) : Prop :=
  T.singularCap ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (λ_ (ModuleCat.of ℤ ℤ)).hom p q (p + q) rfl κ c = d



















end HodgeAtoms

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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Separation.GDelta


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

@[expose] public section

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

/-- The restricted linear section of `L_alg = i^* O(1)` attached to `ℓ = ∑_k a_k x_k`, written in
the frame `x_j` over `X ∩ D₊(x_j)`: the regular function `i^*(ℓ / x_j)` on `i⁻¹ D₊(x_j)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.linear_section"]
def restrictedLinearSection
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (a : Fin 6 → ℂ) (j : Fin 6) :
    Γ(((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left),
      (cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)) :=
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hx : ∀ k : Fin 6, MvPolynomial.X k ∈ 𝒜 1 := fun k =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ k)
  have hℓ : (∑ k, a k • MvPolynomial.X k) ∈ 𝒜 1 :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hx k)
  (cubicHypersurfaceInclusion F hF hhom).app _
    (Proj.awayToSection 𝒜 (MvPolynomial.X j)
      (HomogeneousLocalization.Away.mk 𝒜 (hx j) 1 (∑ k, a k • MvPolynomial.X k)
        (by simpa using hℓ)))

/-- The zero set `Z(a)` of the restricted linear section attached to `ℓ = ∑_k a_k x_k`, for
arbitrary `a`: the complex points of `X` at which every local expression `ℓ / x_j` vanishes
(`Point.evaluate` is `0` off `X ∩ D₊(x_j)`, and the charts `X ∩ D₊(x_j)` cover `X`), that is,
the complex points whose homogeneous coordinates `v` satisfy `ℓ(v) = 0`. It is all of `X(C)` when
`ℓ` vanishes at every complex point of `X`, in particular when `a = 0`. Only when the hyperplane
`ℓ = 0` does not contain `X` is it the support of the zero divisor `X ∩ H` of the section. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.zero_locus"]
def restrictedLinearSectionZeroLocus
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (a : Fin 6 → ℂ) :
    Set (ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) :=
  {z | ∀ j : Fin 6, Point.evaluate _ (restrictedLinearSection F hF hhom a j) z = 0}

/-- The multiplicity normalization of a class on the zero set `Z(a)` of the restricted linear
section (`restrictedLinearSectionZeroLocus`), for arbitrary `a`. A class `c ∈ H_6(Z(a); ℤ)` has
this normalization when, for every point `z ∈ Z(a)`, every holomorphic chart
`φ = (w, w_1, w_2, w_3)` of `X(C)` at `z` whose source
lies in the chart `X ∩ D₊(x_j)`, every `m` and every nowhere-zero holomorphic `u` with
`ℓ / x_j = u · w^m` on the source of `φ`, and every chart `ψ` of `Z(a)` at `z` given by
`(w_1, w_2, w_3)`, the image of `c` in `H_6(Z(a), Z(a) ∖ {z}; ℤ)` is `m • o_{ψ,z}`, where
`o_{ψ,z}` is the complex orientation class `chartLocalClass 3 ψ z`. Near such `z`, `Z(a)` is the
complex submanifold `{w = 0}` and the section vanishes to order `m` along it. When the hyperplane
`ℓ = 0` does not contain `X`, `Z(a)` is the support `|D|` of the divisor `D = X ∩ H` and a class
with this normalization is a fundamental class of the analytic divisor cycle with its vanishing
multiplicities. When `ℓ` vanishes at every complex point of `X` no such chart exists and every
class has the normalization. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.divisor_fundamental_class", no_expose]
def IsHyperplaneDivisorFundamentalClass
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    (a : Fin 6 → ℂ)
    (c : Homology ℤ (TopCat.of (restrictedLinearSectionZeroLocus F hF hhom a)) (2 * 3)) : Prop :=
  letI := private_decl% (cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth)
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let D : Fin 6 → X.left.Opens := fun j =>
    (cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)
  ∀ (z : restrictedLinearSectionZeroLocus F hF hhom a)
    (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
    φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) → z.1 ∈ φ.source →
    ∀ (j : Fin 6) (m : ℕ) (u : ComplexPoint X → ℂ),
      (∀ y ∈ φ.source, y ∈ Point.overOpen (D j)) →
      ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω u φ.source →
      (∀ y ∈ φ.source, u y ≠ 0) →
      (∀ y ∈ φ.source,
        Point.evaluate (D j) (restrictedLinearSection F hF hhom a j) y = u y * (φ y 0) ^ m) →
      ∀ (ψ : OpenPartialHomeomorph (restrictedLinearSectionZeroLocus F hF hhom a) (Fin 3 → ℂ))
        (hz : z ∈ ψ.source),
        (∀ y ∈ ψ.source, y.1 ∈ φ.source ∧ ψ y = fun i => φ y i.succ) →
        (relativeHomologyProjection ℤ (pointComplementPair z) (2 * 3)).hom c =
          (m : ℤ) • chartLocalClass 3 ψ z hz

/-- The multiplicity normalization of `IsHyperplaneDivisorFundamentalClass`, unfolded:
at every regular point the local value of `c` is the multiplicity times the complex
orientation class of the divisor chart. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.divisor_fundamental_class_iff"]
theorem isHyperplaneDivisorFundamentalClass_iff
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    (a : Fin 6 → ℂ)
    (c : Homology ℤ (TopCat.of (restrictedLinearSectionZeroLocus F hF hhom a)) (2 * 3)) :
    IsHyperplaneDivisorFundamentalClass F hF hhom hsmooth a c ↔
    (letI := private_decl% (cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth)
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let D : Fin 6 → X.left.Opens := fun j =>
      (cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j)
    ∀ (z : restrictedLinearSectionZeroLocus F hF hhom a)
      (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) → z.1 ∈ φ.source →
      ∀ (j : Fin 6) (m : ℕ) (u : ComplexPoint X → ℂ),
        (∀ y ∈ φ.source, y ∈ Point.overOpen (D j)) →
        ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω u φ.source →
        (∀ y ∈ φ.source, u y ≠ 0) →
        (∀ y ∈ φ.source,
          Point.evaluate (D j) (restrictedLinearSection F hF hhom a j) y = u y * (φ y 0) ^ m) →
        ∀ (ψ : OpenPartialHomeomorph (restrictedLinearSectionZeroLocus F hF hhom a) (Fin 3 → ℂ))
          (hz : z ∈ ψ.source),
          (∀ y ∈ ψ.source, y.1 ∈ φ.source ∧ ψ y = fun i => φ y i.succ) →
          (relativeHomologyProjection ℤ (pointComplementPair z) (2 * 3)).hom c =
            (m : ℤ) • chartLocalClass 3 ψ z hz) :=
  Iff.rfl




















end HodgeAtoms

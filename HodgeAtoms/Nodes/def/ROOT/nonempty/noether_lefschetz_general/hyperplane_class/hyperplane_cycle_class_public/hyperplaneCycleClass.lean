module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import TauCeti.Topology.VectorBundle.Thom.Class
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.IsIntegralCapProduct
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.IsIntegralCapProduct.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.restrictedLinearSectionZeroLocus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle


/-!
# The cycle class of a hyperplane section of a smooth cubic fourfold

Let `X = V(F) ⊆ P^5_C` be a smooth cubic hypersurface and `T = X(C)` its complex points (a compact
complex manifold of dimension `4`, HodgeConjecture's `ComplexPoint`).

* The theorem: the analytification of the restricted Serre bundle `O(1)|_X` exists as a holomorphic
  line bundle `L` on `T`, trivial over each `W_j = (X ∩ D₊(x_j))(C)` with transition function from
  frame `j` to frame `k` at `z` equal to the value of `x_j / x_k` at `z`, and the integral
  fundamental class `[T] ∈ H_8(T; ℤ)` exists with complex-orientation local classes in every chart
  of the maximal atlas.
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






















/-- The analytification of the restricted Serre bundle `O(1)|_X` exists as a holomorphic line
bundle on `X(C)`, trivial over each chart `W_j` with transition functions `x_j / x_k`, and the
integral fundamental class `[T]` of `T = X(C)` exists with complex-orientation local classes in
every chart of the maximal atlas. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class"]
theorem hyperplaneCycleClass
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom] :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    haveI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
    let T := TopCat.of (ComplexPoint X)
    let i := cubicHypersurfaceInclusion F hF hhom
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    have hx : ∀ j : Fin 6, MvPolynomial.X j ∈ 𝒜 1 := fun j =>
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
    let U : Fin 6 → X.left.Opens := fun j => i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let g : Fin 6 → ∀ k : Fin 6, Γ(X.left, U k) := fun j k =>
      i.app _ (Proj.awayToSection 𝒜 (MvPolynomial.X k)
        (HomogeneousLocalization.Away.mk 𝒜 (hx k) 1 (MvPolynomial.X j)
          (by simpa using hx j)))
    ∃ (L : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6))
      (hL : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω),
      letI := hL
      (∀ j, L.baseSet j = (Point.overOpen (U j) : Set (ComplexPoint X))) ∧
      (∀ (j k : Fin 6) (z : ComplexPoint X), z ∈ Point.overOpen (U j) →
        z ∈ Point.overOpen (U k) →
        L.coordChange j k z = Point.evaluate (U k) (g j k) z • ContinuousLinearMap.id ℂ ℂ) ∧
      ∃ cT : Homology ℤ T (2 * 4),
        ∀ (x : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) → ∀ hx : x ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom cT =
              chartLocalClass 4 φ x hx := by
  let := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  letI := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  intro X T i 𝒜 hx U g
  let : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
  have hLexists : ∃ L : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6),
      (∀ j, L.baseSet j = (Point.overOpen (U j) : Set (ComplexPoint X))) ∧
      (∀ (j k : Fin 6) (z : ComplexPoint X), z ∈ Point.overOpen (U j) →
        z ∈ Point.overOpen (U k) →
        L.coordChange j k z = Point.evaluate (U k) (g j k) z • ContinuousLinearMap.id ℂ ℂ) ∧
      L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := by
    obtain ⟨_, _, L, hLb, hLc, hLs, _⟩ :=
      restrictedSerreBundle_analytification F hF hhom hsmooth
    exact ⟨L, hLb, hLc, hLs⟩
  obtain ⟨L, hLb, hLc, hLs⟩ := hLexists
  let : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hLs
  obtain ⟨cT, hcT, _⟩ := integral_complex_fundamental_class 4 X
  exact ⟨L, hLs, hLb, hLc, cT, hcT⟩

end HodgeAtoms

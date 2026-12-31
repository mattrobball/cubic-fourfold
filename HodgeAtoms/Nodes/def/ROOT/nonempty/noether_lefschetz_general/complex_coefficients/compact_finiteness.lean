module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.rational_coefficient_lift
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Finite dimensional rational homology of a compact smooth manifold

Rational singular homology of a compact Hausdorff smooth manifold without boundary, modelled on
a finite-dimensional real normed space, is finite dimensional in every degree.  Homology is the
homology of the singular chain complex over the coefficient module; `ULift` only places a copy of
`ℚ` in the universe of `T`, so the chain groups are the free `ℚ`-modules on singular simplices,
the complex whose linear dual defines Betti cohomology.

A complex manifold is such a manifold after restricting scalars of its model
(`ModelWithCorners.isManifold_restrictScalars`, `IsManifold.restrictScalars`).

Proof: the manifold has finite CW type (`TauCeti.FiniteCWType.of_isManifold` upstream), so its
singular homology is finitely generated over the noetherian ring `ULift ℚ`
(`TauCeti.finite_singularHomology_of_finiteCWType`), and this transfers to `ℚ`.
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

universe u

/-- Rational singular homology in every degree of a compact Hausdorff smooth manifold without
boundary, modelled on a finite-dimensional real normed space, is finite dimensional over `ℚ`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness"]
theorem HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (n : ℕ) (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace H T] [IsManifold I ∞ T] :
    FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of T)).homology n) := by
  have := TauCeti.FiniteCWType.of_isManifold T I
  exact HodgeAtoms.finiteDimensional_singularHomology_of_finite_uliftRat T n
    (TauCeti.finite_singularHomology_of_finiteCWType T _ n)

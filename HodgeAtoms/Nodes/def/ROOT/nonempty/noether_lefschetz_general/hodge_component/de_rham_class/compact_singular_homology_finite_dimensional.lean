module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import SymplecticGeometry.Geometry.Manifold.DeRham.SmoothFamily.GoodCover
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv

@[expose] public section

open AlgebraicTopology CategoryTheory
open scoped ContDiff Manifold

/-- Real singular homology of a compact Hausdorff boundaryless smooth manifold modelled on
a finite-dimensional space is finite-dimensional in every degree. -/
@[blueprint "compact_singular_homology_finite_dimensional"]
theorem HodgeAtoms.compact_singularHomology_finiteDimensional
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] (k : ℕ) :
    FiniteDimensional ℝ (((singularHomologyFunctor (ModuleCat ℝ) k).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) := by
  let _ : Injective (ModuleCat.of ℝ ℝ) :=
    Module.injective_object_of_injective_module ℝ ℝ
      (inj := Module.injective_of_isSemisimpleRing ℝ ℝ)
  let V := ((singularHomologyFunctor (ModuleCat ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)
  let e : TauCeti.deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ V :=
    (TauCeti.deRhamEquiv I M k).trans
      (((TopCat.of M).singularKroneckerEquiv (R := ModuleCat.of ℝ ℝ)
        (M := ModuleCat.of ℝ ℝ) ℝ k).trans ModuleCat.homLinearEquiv)
  let _ : FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k) :=
    SymplecticGeometry.finiteDimensional_deRhamCohomology
  let _ : FiniteDimensional ℝ (Module.Dual ℝ V) := Module.Finite.equiv e
  exact FiniteDimensional.of_injective (Module.Dual.eval ℝ V) (Module.eval_apply_injective ℝ)

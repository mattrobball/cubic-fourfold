module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Rational classes inside complex singular cohomology: the smooth case

The smooth sibling of `complexCoefficients`: the same pair `(j, β)` of the coefficient
map from rational to complex singular cohomology and its `ℂ`-linear extension, with
the same conclusions, but for a compact Hausdorff smooth manifold without boundary
(modelled on a finite-dimensional real normed space) instead of a compact Hausdorff
topological manifold.  Finiteness of the rational singular homology, and hence the
isomorphism `β`, the injectivity of `j`, and the identification of every rational
subspace with its image, here come from
`finiteDimensional_singularHomology_of_compactManifold` (via TauCeti finite CW type),
not from the topological triangulation route.
-/

public section

open Simplicial CategoryTheory
open scoped BigOperators Simplicial TensorProduct Manifold ContDiff

universe u

namespace HodgeAtoms

/-- The rational-to-complex comparison of singular cohomology in degree `k` for a
compact Hausdorff smooth manifold without boundary: the pair `(j, β)` of the
coefficient map `j : Hᵏ(T, ℚ) →ₗ[ℚ] Hᵏ(T, ℂ)` and its `ℂ`-linear extension `β`,
both those of `rationalToComplexBettiCoefficients`, with the same properties as in
`complexCoefficients`.  The composite of `β` with the swap `x ⊗ z ↦ z ⊗ x` sends
`x ⊗ z` to `z • j x`; under finite-dimensional rational homology `β` is a
`ℂ`-linear equivalence, `j` is injective, and each rational subspace `W` is
`ℚ`-linearly isomorphic to its image under `j`; and these conclusions hold
outright for the compact smooth manifold `T`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients_of_isManifold"]
noncomputable def complexCoefficients_of_isManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace H T] [IsManifold I ∞ T] (k : ℕ) :
    let HQ : ℕ → Type u := fun n ↦ (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{u} ℚ)) n).obj (Opposite.op (TopCat.of T))
    let HC : ℕ → Type u := fun n ↦ (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{u} ℂ)) n).obj (Opposite.op (TopCat.of T))
    letI : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
    let data := rationalToComplexBettiCoefficients (TopCat.of T)
    let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n ↦ (data.1.2.1 n).hom
    let beta : ∀ n, (ℂ ⊗[ℚ] HQ n) →ₗ[ℂ] HC n := fun n ↦
      (j n).liftBaseChange ℂ
    let Hfin : Prop := ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of T)).homology n)
    let Concl : Prop :=
      (∃ e : (ℂ ⊗[ℚ] HQ k) ≃ₗ[ℂ] HC k, e.toLinearMap = beta k) ∧
        Function.Injective (j k) ∧
        ∀ W : Submodule ℚ (HQ k), Nonempty (W ≃ₗ[ℚ] Submodule.map (j k) W)
    {p : ((HQ k →ₗ[ℚ] HC k) × ((ℂ ⊗[ℚ] HQ k) →ₗ[ℂ] HC k)) //
      p = (j k, beta k) ∧
      (∀ (x : HQ k) (z : ℂ), p.2 (TensorProduct.comm ℚ (HQ k) ℂ (x ⊗ₜ[ℚ] z)) = z • p.1 x) ∧
      (Hfin → Concl) ∧
      Concl} := by
  intro HQ HC data j beta Hfin Concl
  refine ⟨(j k, beta k), rfl, ?_, ?_, ?_⟩
  · intro x z
    rw [TensorProduct.comm_tmul, LinearMap.liftBaseChange_tmul]
  · intro hfin
    exact finiteComparison_rationalToComplexCoefficients T hfin k
  · exact finiteComparison_rationalToComplexCoefficients T
      (fun n ↦ finiteDimensional_singularHomology_of_compactManifold I n T) k

end HodgeAtoms

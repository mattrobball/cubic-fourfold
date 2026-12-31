module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Rational classes inside complex singular cohomology

For a topological space `T` and a degree `k`, the coefficient map `j` from rational
to complex singular cohomology and its `ℂ`-linear extension `β` are those of
`rationalToComplexBettiCoefficients`, and the cohomology groups are those of `TauCeti.singularCohomologyFunctor`
with ULift coefficients in the universe of T.
Nothing is rebuilt here: the definition packages `j` and `β` with the comparison
results proved for them.  If the rational singular homology of `T` is finite
dimensional in every degree, in particular if `T` is a compact Hausdorff topological
manifold (locally homeomorphic to `ℝ^d`; a compact smooth manifold is a special case), then
`β` is an isomorphism, `j` is injective, and every rational subspace is `ℚ`-linearly isomorphic to its image
under `j`.

Tensor order: the coefficient map construction extends scalars in the scalar-first
form `ℂ ⊗[ℚ] Hᵏ(T, ℚ)`, and so does `β` here.  The presentation `Hᵏ(T, ℚ) ⊗[ℚ] ℂ` is
obtained from it by the canonical swap `TensorProduct.comm`, and the definition
records that the composite sends `x ⊗ z` to `z • j x`.
-/

@[expose] public section

open Simplicial CategoryTheory
open scoped BigOperators Simplicial TensorProduct Manifold ContDiff

universe u

namespace HodgeAtoms

/-- The rational-to-complex comparison of singular cohomology in degree `k`: the pair
`(j, β)` of the coefficient map `j : Hᵏ(T, ℚ) →ₗ[ℚ] Hᵏ(T, ℂ)` and its `ℂ`-linear
extension `β`, both those of `rationalToComplexBettiCoefficients`, with the following
properties.  The composite of `β` with the swap `x ⊗ z ↦ z ⊗ x` sends `x ⊗ z` to
`z • j x`.  If all rational singular homology groups of `T` are finite dimensional,
or if `T` is a compact Hausdorff topological manifold locally homeomorphic to `ℝ^d` (in
particular a compact Hausdorff smooth manifold), then `β` is a `ℂ`-linear equivalence, `j` is injective, and each
rational subspace `W` is `ℚ`-linearly isomorphic to its image `j '' W`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients"]
noncomputable def complexCoefficients (T : Type u) [TopologicalSpace T] (k : ℕ) :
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
      (∀ (d : ℕ) [T2Space T] [CompactSpace T]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) T], Concl)} := by
  intro HQ HC data j beta Hfin Concl
  refine ⟨(j k, beta k), rfl, ?_, ?_, ?_⟩
  · intro x z
    rw [TensorProduct.comm_tmul, LinearMap.liftBaseChange_tmul]
  · intro hfin
    exact finiteComparison_rationalToComplexCoefficients T hfin k
  · intro d _ _ _
    exact finiteComparison_rationalToComplexCoefficients T
      (fun n ↦ finiteDimensional_singularHomology_of_compactTopologicalManifold (d := d) n T) k

end HodgeAtoms

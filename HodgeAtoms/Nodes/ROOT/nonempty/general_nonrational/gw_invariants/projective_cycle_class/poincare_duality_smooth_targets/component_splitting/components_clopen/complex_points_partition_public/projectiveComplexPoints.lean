module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- The complex points `Y(ℂ) ⊆ ℙⁿ(ℂ)` of a morphism `i : Y ⟶ ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]`: the classes
`[v]` with `f(v) = 0` for every homogeneous `f` of degree `d` in the saturated homogeneous ideal of
`Y`, i.e. those `f` whose restriction to `Y` is the zero section of `𝒪_Y(d)`. Since `𝒪(d)` is
trivialised on the standard chart `D₊(xⱼ)` by `xⱼᵈ`, with `f` corresponding to `f / xⱼᵈ`, the
condition is that for every `j` the pullback of `f / xⱼᵈ ∈ Γ(D₊(xⱼ), 𝒪)` to `Y ×_{ℙⁿ} D₊(xⱼ)` is
zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition.projective_complex_points"]
def projectiveComplexPoints (n : ℕ) {Y : Scheme.{0}}
    (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    Set (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
  {p | ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
      (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
      (∀ j : Fin (n + 1),
        have hj : (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ) ∈
            MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1 := by
          simpa [MvPolynomial.mem_homogeneousSubmodule] using MvPolynomial.isHomogeneous_X ℂ j
        Scheme.Γ.map (pullback.snd i (Proj.awayι
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X j) hj
          Nat.one_pos)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ)))).inv
            (HomogeneousLocalization.Away.mk _ hj d f (by simpa using hf))) = 0) →
      ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
        MvPolynomial.eval v f = 0}




end

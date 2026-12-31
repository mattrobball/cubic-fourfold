module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- Pull a Seidel fibre class back along a continuous evaluation on a fixed
coarse space. The twist is the integer `k`: with `true` the rank-one factor
`t` and `false` the loop factor `b` of `Bool → ℂˣ`, the rank-two action on
`W` is the given `ℂˣ`-action pulled back along `seidelFibreCharacter k`,
`u ↦ u true * u false ^ (-k)`, i.e. `(t, b) ↦ t * b ^ (-k)`
(`SeidelFibreCohomology k W`). The source `M` carries the trivial rank-two
action, and the Borel pullback is along the identity homomorphism of
`Bool → ℂˣ`; equivariance is the fixed-image hypothesis at
`seidelFibreCharacter k u`. The construction is indexed by `k`, and the
twisted action and domain may (not must) depend on `k`: pullback along
`seidelFibreCharacter k` sends the original rank-one character class to
`lambda - k * z` in rank-two coordinate classes, while the evaluation
pullback along the identity fixes those classes and preserves that
expression. Coefficients are fixed to `ℂ` because the Borel
pullback and homogeneous-localization providers are `ℂ`-algebra providers. -/
@[blueprint "fixed_borel_marked_pullback"]
def fixedBorelMarkedPullback (k : ℤ) {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (TopCat.of M) j : Type)]
    (ev : C(M, W)) (hfixed : ∀ (t : ℂˣ) (x : M), t • ev x = ev x) :
    SeidelFibreCohomology k W →ₐ[ℂ] (HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing M ℚ) := by
  letI : MulAction (Bool → ℂˣ) M := Action.instMulAction (Action.trivial (V := Type) _ M)
  letI : ContinuousSMul (Bool → ℂˣ) M := ⟨continuous_snd⟩
  let χ : (Bool → ℂˣ) →* ℂˣ := seidelFibreCharacter k
  letI := seidelFibreAction k W
  letI := seidelFibreAction_continuousSMul k W
  let pull := torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id ev
    (fun u x => (hfixed (χ u) x).symm)
  exact (trivialTorusBorelRationalCoordinates M (fun _ _ => rfl)).comp pull

end HodgeAtoms

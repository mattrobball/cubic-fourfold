module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fixed_end_borel_descendant_sum
public import HodgeAtoms.Nodes.change.fixed_end_coarse_marked_pullback

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "LocH(" X ")" => A ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ
local notation "z" => algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X false)

variable {r : ℕ} {X : AffineEquivariantDMStack ℂ r} {L : StackOver S}
variable {forget : StackOver.Hom L X.toStackOver} {F W : AS}
variable {attaching : StackOver.Hom L (StackOver.ofAlgSpace F)}
variable [MulAction ℂˣ (An(W))] [ContinuousSMul ℂˣ (An(W))]

/-- The finite Borel data for each actual connected component of the fixed
stable end. The marked evaluations on the end are placed in the order of the
non-attaching marks.

Here `z` is the image in `A = HomogeneousParameterLocalization ℂ` of
`MvPolynomial.X false`, the loop parameter. The `invertible` field requires,
for every component `c` with cotangent class `cotangent c`: at the zero end
(`atInfinity = false`) that `z ⊗ₜ[ℚ] 1 - cotangent c` is a unit, and at the
infinity end (`atInfinity = true`) that `(-z) ⊗ₜ[ℚ] 1 - cotangent c` is a
unit. The sign at infinity negates only `z`, not the whole factor: at infinity
the factor is `-z - cotangent c`, never `-(z - cotangent c)`. -/
@[blueprint "seidel_stable_end_borel_data"]
structure SeidelStableEndBorelData (m : ℕ) (atInfinity : Bool) where
  finite : Finite (ConnectedComponents (StackPoints L.X))
  components : ∀ c, FixedEndBorelDescendantComponent X forget attaching c
  finiteCohomology : ∀ c j, Module.Finite ℚ (Cohomology ℚ (An((components c).coarse)) j : Type)
  marked : Fin (m + 1) → StackOver.Hom L (StackOver.ofAlgSpace W)
  marksFixed : ∀ c j (t : ℂˣ) (x : An((components c).coarse)),
    t • (components c).coarseMarkedEvaluation (marked j) x =
      (components c).coarseMarkedEvaluation (marked j) x
  cotangent : ∀ c, LocH((components c).coarse)
  invertible : ∀ c,
    if atInfinity then
      IsUnit ((-z) ⊗ₜ[ℚ]
        (1 : OrdinaryCohomologyRing (An((components c).coarse)) ℚ) - cotangent c)
    else
      IsUnit (z ⊗ₜ[ℚ]
        (1 : OrdinaryCohomologyRing (An((components c).coarse)) ℚ) - cotangent c)

end HodgeAtoms

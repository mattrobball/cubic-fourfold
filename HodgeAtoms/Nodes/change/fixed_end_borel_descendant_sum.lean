module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fixed_end_borel_descendant_component
public import Mathlib.Data.Fintype.EquivFin

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
local notation "LocH(" X ")" => A ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ
local notation "z" => algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X false)

variable {r : ℕ} {X : AffineEquivariantDMStack ℂ r} {L : StackOver S}
variable {forget : StackOver.Hom L X.toStackOver} {F : AS}
variable {attaching : StackOver.Hom L (StackOver.ofAlgSpace F)}
variable [Finite (ConnectedComponents (StackPoints L.X))]

/-- The stable end sum in localized Borel cohomology. The index runs over
every connected component of the supplied fixed stack. Each summand uses the
actual inclusion, virtual localization term and attaching evaluation in that component. -/
@[blueprint "fixed_end_borel_descendant_sum"]
def fixedEndBorelDescendantSum
    (D : ∀ c, FixedEndBorelDescendantComponent X forget attaching c)
    (b n : ℕ) [T2Space (An(F))] [ChartedSpace (Fin b → ℝ) (An(F))] [CompactSpace (An(F))]
    (o : TauCeti.HomologicalOrientation (An(F)) (Fin b → ℝ) b)
    (inputs : ∀ c, Fin n → LocH((D c).coarse))
    (normalEuler : LocH(F)) (ψ : ∀ c, LocH((D c).coarse)) (atInfinity : Bool)
    (hPole : ∀ c, IsUnit ((if atInfinity then -z else z) ⊗ₜ[ℚ]
      (1 : OrdinaryCohomologyRing (An((D c).coarse)) ℚ) - ψ c)) : LocH(F) := by
  classical
  letI := Fintype.ofFinite (ConnectedComponents (StackPoints L.X))
  exact ∑ c, (D c).pushforward b n o (inputs c) normalEuler (ψ c) atInfinity (hPole c)

end HodgeAtoms

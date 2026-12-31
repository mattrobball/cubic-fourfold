module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fixed_borel_marked_pullback
public import HodgeAtoms.Nodes.change.fixed_end_borel_descendant_component

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
local notation "LocH(" X ")" =>
  HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ

variable {r : ℕ} {X : AffineEquivariantDMStack ℂ r} {L : StackOver S}
variable {forget : StackOver.Hom L X.toStackOver} {F W : AS}
variable {attaching : StackOver.Hom L (StackOver.ofAlgSpace F)}
variable {c : ConnectedComponents (StackPoints L.X)}
variable [MulAction ℂˣ (An(W))] [ContinuousSMul ℂˣ (An(W))]

/-- The analytic marked evaluation on the coarse space is the coarse factor of
the marked evaluation composed with the component inclusion. -/
def FixedEndBorelDescendantComponent.coarseMarkedEvaluation
    (D : FixedEndBorelDescendantComponent X forget attaching c)
    (mark : StackOver.Hom L (StackOver.ofAlgSpace W)) :
    C(An(D.coarse), An(W)) :=
  (complexAlgebraicSpaceRealization.map
    (coarseModuliFactorOver D.inclusion.isDM D.coarseMap D.isCoarse
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ D.inclusion.component mark)).val).hom

/-- Pull the fibre class back by the actual marked evaluation on the component. -/
@[blueprint "fixed_end_coarse_marked_pullback"]
def FixedEndBorelDescendantComponent.markedBorelPullback
    (D : FixedEndBorelDescendantComponent X forget attaching c)
    [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (An(D.coarse)) j : Type)]
    (k : ℤ) (mark : StackOver.Hom L (StackOver.ofAlgSpace W))
    (hfixed : ∀ (t : ℂˣ) (x : An(D.coarse)),
      t • D.coarseMarkedEvaluation mark x = D.coarseMarkedEvaluation mark x) :
    SeidelFibreCohomology k (An(W)) →ₐ[ℂ] LocH(D.coarse) :=
  fixedBorelMarkedPullback k (D.coarseMarkedEvaluation mark) hfixed

end HodgeAtoms

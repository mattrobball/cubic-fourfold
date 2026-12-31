module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Torus n) (Z).stack (Z).action

/-- On a homogeneous element the induced comparison first evaluates at the mixed
space and then uses the comparison for the quotient torsor. -/
theorem equivariantChowInducedTestComparison_apply (Z : AffineEquivariantDMStack k s)
    (W : AffineEquivariantDMStack k r) (j : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Quot r W) (Mixed a Z))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (x : EquivariantChowGroup Z j) :
    equivariantChowInducedTestComparison Z W j a hZ hW e he x =
      (Classical.choose (equivariantChowTorsorComparison_exists W (Mixed a Z)
        ((Z.comparisons j).mixedDM a) hW e he (j + a.pair.dimension - s)))
          (equivariantChowEval Z j hZ a x) := by
  unfold equivariantChowInducedTestComparison
  rfl

end HodgeAtoms.Stack

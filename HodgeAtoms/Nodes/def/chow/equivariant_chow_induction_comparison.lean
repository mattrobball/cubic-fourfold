module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison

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

/-- The evaluation on the source mixed space followed by the stable flat comparison
to the equivariant homology of the induced test. -/
def equivariantChowInducedTestComparison (Z : AffineEquivariantDMStack k s)
    (W : AffineEquivariantDMStack k r) (j : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Quot r W) (Mixed a Z))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) :
    EquivariantChowGroup Z j ≃ₗ[ℚ]
      EquivariantChowGroup W (j + a.pair.dimension - s + r) :=
  let n : ℤ := j + a.pair.dimension - s
  let C := rationalChowGroup (Mixed a Z).X n
  let E : EquivariantChowGroup Z j ≃ₗ[ℚ] C := equivariantChowEval Z j hZ a
  let D : C ≃ₗ[ℚ] EquivariantChowGroup W (n + r) :=
    Classical.choose (equivariantChowTorsorComparison_exists
      W (Mixed a Z) ((Z.comparisons j).mixedDM a) hW e he n)
  E.trans D

end HodgeAtoms.Stack

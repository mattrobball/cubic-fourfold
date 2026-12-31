module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torus

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- A free good-pair open gives an induced test that is again a separated
finite-type DM stack, with its quotient identified with the source mixed space. -/
@[blueprint "equivariant_chow_induced_test_exists"]
theorem equivariantChowInducedTest_exists (ρ : Torus s ⟶ Torus r)
    (X : AffineEquivariantDMStack k r)
    (g : EquivariantChowTest (X.restrictGroup ρ)) (j : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension) :
    letI := a.pair.action
    ∃ (w : EquivariantChowTest X)
      (e : StackOver.Hom (stackActionQuotient (Torus r) w.source.stack w.source.action)
        (a.mixed (stackActionQuotientForget (Torus s) g.source.stack g.source.action))),
      IsEquivariantChowInducedTest ρ g a w e ∧
      (Nonempty (GeometricPoint g.source.toStackOver.X) →
        Nonempty a.pair.openTorsor.E.left → Nonempty (GeometricPoint w.source.toStackOver.X)) :=
  equivariantChowInducedTest_of_induction ρ (exists_torusInduction ρ) X g j a

end HodgeAtoms.Stack

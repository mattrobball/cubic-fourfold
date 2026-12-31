module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "OpChow" X:max => equivariantOperationalChowRing X
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Torus n) (Z).stack (Z).action

/-- In each degree the restriction is obtained by conjugating evaluation on
an induced test by the stable mixed-space comparisons. -/
def IsEquivariantOperationalChowRestriction
    (ρ : Torus s ⟶ Torus r) (X : AffineEquivariantDMStack k r)
    (R : OpChow X →ₐ[ℚ] OpChow (X.restrictGroup ρ)) : Prop :=
  let Xρ := X.restrictGroup ρ
  (∀ (p : ℤ) (c : OpChow X), c.val ∈ EquivariantOperationalChowClass X p →
    (R.toFun c).val ∈ EquivariantOperationalChowClass Xρ p) ∧
  ∀ (g : EquivariantChowTest Xρ) (j p : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension)
    (ha : g.source.toStackOver.chowDimension - (j - p) < a.codim)
    (hZ : Nonempty (GeometricPoint g.source.toStackOver.X))
    (w : EquivariantChowTest X) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (e : StackOver.Hom (Quot r w.source) (Mixed a g.source))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
    IsEquivariantChowInducedTest ρ g a w e →
    let a' : EdidinGrahamStablePair (K := k) s (j - p) g.source.toStackOver.chowDimension :=
      ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    let F := equivariantChowInducedTestComparison g.source w.source j a hZ hW e he
    let F' := equivariantChowInducedTestComparison g.source w.source (j - p) a' hZ hW e he
    ∀ (c : OpChow X), c.val ∈ EquivariantOperationalChowClass X p →
      EquivariantChowTransport g.source w.source j p a.pair.dimension F F'
        ((R.toFun c).val g) (c.val w)


end HodgeAtoms.Stack

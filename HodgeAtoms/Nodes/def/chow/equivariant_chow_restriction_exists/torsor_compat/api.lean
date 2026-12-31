module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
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

/-- The chosen torsor comparison is the map supplied by the stable pullback theorem. -/
theorem torsorComp_def (W : AffineEquivariantDMStack k r) (M : StackOver (Spec (CommRingCat.of k)))
    (hM : IsSeparatedDMFiniteType M) (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Quot r W) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ) :
    torsorComp W M hM hW e he n =
      Classical.choose (equivariantChowTorsorComparison_exists W M hM hW e he n) := by
  rfl

/-- The induced comparison factors through evaluation and the torsor comparison. -/
theorem equivariantChowInducedTestComparison_eq_trans (Z : AffineEquivariantDMStack k s)
    (W : AffineEquivariantDMStack k r) (j : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Quot r W) (Mixed a Z))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) :
    equivariantChowInducedTestComparison Z W j a hZ hW e he =
      (equivariantChowEval Z j hZ a).trans
        (torsorComp W (Mixed a Z) ((Z.comparisons j).mixedDM a) hW e he
          (j + a.pair.dimension - s)) := by
  rfl

end HodgeAtoms.Stack

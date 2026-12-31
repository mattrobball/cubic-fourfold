module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_operational_chow_class_mem_ring
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cap with the `j`-th equivariant Chern class of a finite locally free module on the
action quotient, on character-localized equivariant Chow homology. The homogeneous class is
included in the ring of finite sums of homogeneous operational classes. -/
@[blueprint "localized_equivariant_chern_cap"]
def localizedEquivariantChernCap {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X) (j : ℕ) :
    Module.End (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) :=
  localizedEquivariantChowCap X
    ⟨_, equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X E j)⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Families of arithmetic genus zero

A morphism of schemes `π : X ⟶ S` has genus zero when the first cohomology of the structure
sheaf of every geometric fibre vanishes. Stated over any base scheme `S` (no base field), at
any universe, on TauCeti's native Zariski cohomology of sheaves of modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

namespace Stack

/-- A morphism of schemes `π : X ⟶ S` has (arithmetic) genus zero when, for every algebraically
closed field `K` and every geometric point `s : Spec K ⟶ S`, the first cohomology group
`H¹(X_s, 𝒪_{X_s})` of the structure sheaf of the fibre `X_s = X ×_S Spec K` is zero. -/
@[blueprint "def.stack_layer.genus_zero"]
def GenusZero {X S : Scheme.{u}} (π : X ⟶ S) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    Subsingleton (Cohomology (SheafOfModules.unit (pullback π s).ringCatSheaf) 1)

end Stack

end HodgeAtoms

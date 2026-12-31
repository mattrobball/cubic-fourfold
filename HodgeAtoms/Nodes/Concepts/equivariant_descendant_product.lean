module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Multiply the evaluation pullbacks and first Chern powers in marking order. -/
@[blueprint "equivariant_descendant_product"]
def equivariantDescendantProduct {k : Type u} [Field k] {r n : ℕ}
    (M Y : AffineEquivariantDMStack k r) (ev : Fin n → (M.action.action ⟶ Y.action.action))
    (line : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) M.stack M.action).X)
    (insertion : Fin n → equivariantOperationalChowRing Y) (a : Fin n → ℕ) :
    equivariantOperationalChowRing M := by
  let factor (i : Fin n) : equivariantOperationalChowRing M :=
    equivariantOpPullback (k := k) (r := r) (X' := M) (X := Y) (ev i) (insertion i) *
      (equivariantChowHomogeneousOperation M 1 (equivariantChowChernClass M (line i) 1)) ^ a i
  exact (List.ofFn factor).prod

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Projection formula for an equivariant proper map and an arbitrary operational
class, acting on total rational equivariant Chow homology. -/
@[blueprint "equivariant_chow_proper_cap"]
theorem equivariantChowProperCap {k : Type u} [Field k] {r : ℕ}
    (X Y : AffineEquivariantDMStack k r) (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f))
    (c : equivariantOperationalChowRing Y) (x : equivariantChowTotalModule X) :
    let push := equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf)
    equivariantOpCap Y c (push x) = push (equivariantOpCap X (equivariantOpPullback f c) x) := by
  have natural := equivariantOperationalChow_isNatural Y c
  have h := natural.1 X (f ≫ 𝟙 _) (𝟙 _ ≫ f) ⟨(ρ_ f) ≪≫ (λ_ f).symm⟩
  change (c.val (EquivariantChowTest.mk Y (𝟙 _))) _ =
    (equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf))
      ((c.val (EquivariantChowTest.mk X (𝟙 _ ≫ f))) x)
  rw [← h]
  exact natural.2.1 X Y f hf (𝟙 Y.action.action) x

end HodgeAtoms.Stack

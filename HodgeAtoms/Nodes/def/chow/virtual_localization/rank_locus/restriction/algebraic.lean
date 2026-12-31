module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The action quotient of a torus-equivariant Deligne--Mumford stack by the split torus is an
algebraic stack. -/
@[blueprint "rank_locus_restriction_quotient_algebraic"]
theorem isAlgebraicStack_stackActionQuotient {X : AffineEquivariantDMStack k r} :
    IsAlgebraicStack (stackActionQuotient Tgrp X.stack X.action).X := by
  have : AddGroup.FG (ULift.{u} (Fin r) →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Smooth (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))).hom :=
    TauCeti.GroupScheme.IsSplitTorus.smooth
      (TauCeti.GroupScheme.isSplitTorus_iff.mpr
        ⟨ULift.{u} (Fin r) →₀ ℤ, inferInstance, inferInstance, inferInstance,
          ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (ULift.{u} (Fin r) →₀ ℤ) k).symm⟩⟩)
  have hX := X.isDM
  exact stackActionQuotient_isAlgebraicStack Tgrp X.stack X.action hX.1

end HodgeAtoms.Stack

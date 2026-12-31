module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong

/-!
# The map of mixed spaces at a good pair
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The map of mixed spaces at a good pair which is induced by an equivariant map. -/
noncomputable def EdidinGrahamStablePair.mixedMap {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (Z X : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ X.action.action) :
    StackOver.Hom (a.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))
      (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)) :=
  stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying X.stack X.action f

end HodgeAtoms.Stack

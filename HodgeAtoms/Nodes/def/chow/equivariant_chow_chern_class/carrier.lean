module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- On the mixed space of the source of a test map, the bundle pulled back from the composite
test is the pullback along the mixed map of the bundle on the mixed space of the target. -/
theorem mixedBundle_carrier_iso (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (g : Z.action.action ⟶ X.action.action) {v d : ℤ}
    (b : EdidinGrahamStablePair (K := k) r v d) :
    Nonempty
      ((stackFiniteLocallyFree_pullback
          (b.toQuotient (stackActionQuotientForget Tgrp Z'.stack Z'.action)).left
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp Z'.stack X.stack Z'.action X.action (h ≫ g)).left
            E)).carrier ≅
        (stackFiniteLocallyFree_pullback
          (stackActionMixedQuotientMapAlong Tgrp Z'.stack Z'.action b.classifying Z.stack
            Z.action h).left
          (stackFiniteLocallyFree_pullback
            (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g).left
              E))).carrier) := by
  obtain ⟨-, -, hcart, -⟩ :=
    equivariantChow_mixedFunctoriality b.pair b.classifying b.classifies
      Z'.stack Z.stack Z'.action Z.action Z'.isDM Z.isDM h
  rw [EdidinGrahamStablePair.toQuotient_def, EdidinGrahamStablePair.toQuotient_def]
  obtain ⟨σ⟩ := nonempty_square_paste_iso _ _ _ _ _ _ hcart.twoCell
    (stackActionQuotientMap_comp Tgrp Z'.stack Z.stack X.stack Z'.action Z.action X.action h g)
  obtain ⟨c⟩ := pullback_three_two_carrier_iso _ _ _ _ _ σ E
  exact ⟨c.symm⟩

end HodgeAtoms.Stack

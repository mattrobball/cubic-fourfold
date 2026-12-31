module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- If an equivariant closed immersion `i` factors through an equivariant closed immersion `g` by an
equivariant map `w`, up to an equivariant isomorphism, then `w` is a closed immersion. -/
theorem isClosedImmersion_equivariant_factor {Y Z X : AffineEquivariantDMStack k r}
    (w : Y.action.action ⟶ Z.action.action) (g : Z.action.action ⟶ X.action.action)
    (i : Y.action.action ⟶ X.action.action) (c : w ≫ g ≅ i)
    (hg : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action i).left) :
    IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action Z.stack Z.action w).left := by
  obtain ⟨e⟩ := coherentActionUnderlyingMap_comp_iso Tgrp Y.stack Z.stack X.stack
    Y.action Z.action X.action w g i c
  have hcomp : IsClosedImmersion
      ((coherentActionUnderlyingMap Tgrp Y.stack Y.action Z.stack Z.action w).left ≫
        (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left) :=
    isRepresentableWith_of_iso e.symm hi
  refine isRepresentableWith_of_comp_fullyFaithful _ _ ?_ ?_ hcomp
  · exact (isRepresentableWith_iff _).mp hg |>.1
  · intro T
    exact (isClosedImmersion_fibrewise_fullyFaithful _ hg T).symm

end HodgeAtoms

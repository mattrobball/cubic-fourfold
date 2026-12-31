module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_scheme_equiv
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The morphism of action quotients induced by an equivariant map whose underlying morphism is
a representable open immersion is a representable open immersion. -/
@[blueprint "equivariant_open_immersion_quotient_map"]
theorem representableOpenImmersion_equivariantQuotientMap {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : representableOpenImmersion _ _
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left) :
    representableOpenImmersion _ _ (equivariantQuotientMap F X i) := by
  obtain ⟨k, t, hsq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian Tgrp
    F.stack X.stack F.action X.action i
  exact representableOpenImmersion_of_isTwoCartesian_of_locallyLiftable hsq hlift hi

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.integral_inclusion
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.top_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.quotient_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A geometric equivariant closed lift gives the required equality of
equivariant classes for a single integral mixed-space cycle. -/
theorem equivariantChowFlatPullback_integral_lift
    (U Z : AffineEquivariantDMStack k r)
    (hU : Nonempty (GeometricPoint U.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (i : ℤ) (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (f : U.action.action ⟶ Z.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action f).left)
    (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action f).left b.pair.dimension)
    (e : StackOver.Hom (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))
      (stackActionQuotient Tgrp U.stack U.action))
    (he : e.left.IsFiberwiseEquiv)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp (equivariantQuotientMap U Z f))
      (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left)
    (I : IntegralSubstack.IntegralClosedSubstack
      (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)))
    (hi : I.dimension = WithBot.some ((i + b.pair.dimension - r : ℤ).toNat : ℕ∞) ∧
      0 ≤ i + (b.pair.dimension : ℤ) - r)
    (V : AffineEquivariantDMStack k r) (hV : Nonempty (GeometricPoint V.toStackOver.X))
    (j : V.action.action ⟶ U.action.action)
    (hj : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j).left)
    (g : StackOver.Hom (stackActionQuotient Tgrp U.stack U.action)
      (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)))
    (hg : g.left.IsFiberwiseEquiv)
    (h : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp g.left)
      (Pseudofunctor.StrongTrans.id _))
    (l : StackOver.Hom (stackActionQuotient Tgrp V.stack V.action) (I.W.toStackOver (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))))
    (hl : l.left.IsFiberwiseEquiv)
    (w : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (l.left.vcomp (I.W.inclusionOver (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))).left) ((equivariantQuotientMap V U j).vcomp g.left)) :
    ∃ hjp : IsProperMorphismDMStacks V.isDM U.isDM
      (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j),
    equivariantChowFlatPullback U Z f hf b.pair.dimension hd i
      ((equivariantChowEval Z i hZ b).symm (closedSubstackFundamentalChowClass _
        ((Z.comparisons i).mixedDM b) I.W (i + b.pair.dimension - r))) =
    equivariantChowPushforward V U j hjp (i + b.pair.dimension)
      (equivariantChowFundamentalClass V (i + b.pair.dimension) hV) := by
  let M := b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)
  let hM := (Z.comparisons i).mixedDM b
  have hI := closedSubstack_inherits_stack_properties M I
  have hp := closedSubstack_inclusionOver_isProper (X := M) hM I.W hI
  have hY := isSeparatedDMFiniteType_of_isFiberwiseEquiv e he hM
  obtain ⟨l', hl', _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv l hl
  have hX := isSeparatedDMFiniteType_of_isFiberwiseEquiv l' hl' hI
  have hjp := isProperMorphismDMStacks_of_isClosedImmersion V.isDM U.isDM
    (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j) hj
  have hp' := isProperMorphismDMStacks_of_isClosedImmersion hX hY
    (stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j)
    (isClosedImmersion_equivariantQuotientMap j hj)
  have hx := chowProperPushforward_integral_inclusion_top hM I hI hp _ hi
  obtain ⟨J, hJ, hpush⟩ := chowProperPushforward_top_transport hI hM hX hY
    (I.W.inclusionOver M) hp (stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j)
    hp' e g hg h l hl w I.W (i + b.pair.dimension - r) hx
  refine ⟨hjp, ?_⟩
  have ht := equivariantChowFlatPullback_eq_pushforward_of_quotient U Z hU hZ i b f hf hd
    e he cell J V hV hX hY j hjp hp' hpush
  erw [hJ] at ht
  exact ht

end HodgeAtoms.Stack

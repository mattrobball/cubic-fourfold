module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- An equivariant map is flat of pure relative dimension `n` when the map it induces on the
quotients, identified with stacks `M'` and `M`, is. -/
theorem flat_pure_of_quotient_square (V W : AffineEquivariantDMStack k r)
    (φ : V.action.action ⟶ W.action.action) (M' M : StackOver (Spec (CommRingCat.of k)))
    (d : StackOver.Hom (stackActionQuotient Tgrp V.stack V.action) M')
    (hd : ∀ x : Scheme.{u}ᵒᵖ, (d.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (stackActionQuotient Tgrp W.stack W.action) M)
    (he : ∀ x : Scheme.{u}ᵒᵖ, (e.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (π : StackOver.Hom M' M)
    (hsq : Nonempty (@Iso ((stackActionQuotient Tgrp V.stack V.action).X.toSchPseudofunctor ⟶
        M.X.toSchPseudofunctor) _
      ((stackActionQuotientMap Tgrp V.stack W.stack V.action W.action φ).left ≫ e.left)
      (d.left ≫ π.left)))
    {n : ℕ} (hπ : IsFlatMorphismDMStacks π.left) (dπ : IsPureRelativeDimensionDMStacks π.left n) :
    IsFlatMorphismDMStacks
        (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action φ).left ∧
      IsPureRelativeDimensionDMStacks
        (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action φ).left n := by
  obtain ⟨i⟩ := hsq
  have h : IsTwoCartesian d.left
      (stackActionQuotientMap Tgrp V.stack W.stack V.action W.action φ).left π.left e.left :=
    isTwoCartesian_of_isFiberwiseEquiv
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => hd (op U))
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => he (op U))
      i.inv.as fun U => ⟨i.hom.as.app U, congrArg (fun z => z.as.app U) i.inv_hom_id,
        congrArg (fun z => z.as.app U) i.hom_inv_id⟩
  obtain ⟨_, _, hc, -⟩ := stackActionQuotientMap_unit_isTwoCartesian Tgrp V.stack W.stack
    V.action W.action φ
  obtain ⟨h₁, h₂⟩ := isFlat_and_pure_of_isTwoCartesian_left h hπ dπ
  exact isFlat_and_pure_of_isTwoCartesian_left hc h₁ h₂

end HodgeAtoms.Stack

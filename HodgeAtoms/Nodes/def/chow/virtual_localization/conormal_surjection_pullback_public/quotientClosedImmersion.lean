module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.closed_immersion_etale_local
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_fibre_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep_transport
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The morphism of action quotients induced by an equivariant closed immersion is a closed
immersion. -/
@[blueprint "equivariant_closed_immersion_quotient_map"]
theorem isClosedImmersion_equivariantQuotientMap {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left) :
    IsClosedImmersion (equivariantQuotientMap F X i) := by
  have : AddGroup.FG (ULift.{u} (Fin r) →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Smooth (Grp.X Tgrp).hom := TauCeti.GroupScheme.IsSplitTorus.smooth
    (TauCeti.GroupScheme.isSplitTorus_iff.mpr
      ⟨ULift.{u} (Fin r) →₀ ℤ, inferInstance, inferInstance, inferInstance,
        ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (ULift.{u} (Fin r) →₀ ℤ) k).symm⟩⟩)
  obtain ⟨κ, t, hsq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian_etale Tgrp
    F.stack X.stack F.action X.action i
  obtain ⟨cell, hcell⟩ := hsq.exists_lift_isEquivalence
  let f := equivariantQuotientMap F X i
  let j := (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left
  let P : BaseHomProperty.{u} :=
    fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q
  have hsnd : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) := by
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t κ j cell
    have : ∀ b, (L.app b).toFunctor.IsEquivalence := fun b => hcell b.as
    let e := L.equivalenceOfIsEquivalence
    have h₁ : IsRepresentableWith P
        (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) :=
      isRepresentableWith_of_iso
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t κ j cell).symm
        ((isClosedImmersion_iff_isRepresentableWith _).1 hi)
    have h₂ := h₁.comp_equivalence e.symm
    exact isRepresentableWith_of_iso
      ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso e.counit
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) ≪≫ λ_ _) h₂
  refine isClosedImmersion_of_etaleLocal _ fun T t' => ?_
  obtain ⟨W, g, hEt, hsurj, y, ⟨e⟩⟩ := hlift T
    ((Pseudofunctor.yonedaEvaluation.{u + 1}
      (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor T).obj t')
  refine ⟨fun _ => W, fun _ => g, fun _ => hEt, fun x => hsurj.surj x, fun _ => ?_⟩
  let E := Pseudofunctor.yonedaEquiv.{u + 1}
    (StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2).X.toSchPseudofunctor W
  let ym := E.inverse.obj y
  have α : (show (schemeStack W).toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor from ym.vcomp t) ≅
      (schemeStackMap g).vcomp t' := by
    refine (Pseudofunctor.yonedaEquiv.{u + 1}
      (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor W).functor.preimageIso ?_
    refine (show _ ≅ (t.app ⟨op W⟩).toFunctor.obj y from
      (t.app ⟨op W⟩).toFunctor.mapIso (E.counitIso.app y)) ≪≫ e ≪≫ ?_
    refine ((Cat.Hom.toNatIso (t'.naturality g.op.toLoc)).app
      ((Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T))).symm ≪≫
      eqToIso (congrArg (t'.app ⟨op W⟩).toFunctor.obj ?_)
    refine (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective ?_
    change g ≫ 𝟙 T = 𝟙 W ≫ g
    rw [Category.comp_id, Category.id_comp]
  obtain ⟨R₁, h₁⟩ := hsnd.2.2 W ym
  obtain ⟨Eq, hNat, hSnd⟩ := dmPullbackProjectionFiberEquiv.{u + 1, u, u + 1, u} f t ym
  obtain ⟨R₂, hsig⟩ := dmPullbackProjectionSpaceRepTransportSymm f t ym Eq hNat hSnd R₁
  have h₂ : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R₂.toBase :=
    (congrArg (fun σ : Σ G : SchemePresheaf.{u}, G ⟶ yoneda.obj W =>
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion σ.2) hsig).symm ▸ h₁
  exact SpaceRep.iso_congr_point (P := P) α R₂ h₂

end HodgeAtoms.Stack

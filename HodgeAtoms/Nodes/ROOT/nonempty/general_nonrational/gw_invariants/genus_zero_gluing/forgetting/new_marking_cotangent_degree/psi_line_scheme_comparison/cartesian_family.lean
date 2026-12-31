module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.cartesian_transfer
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- A map from the lifted scheme stack is identified with the lift of a given
stack map by an isomorphism at the identity point. -/
theorem lifted_scheme_iso_of_id {C : Scheme.{0}} {D : StackInGroupoids.{0}}
    (k : (schemeStack C).toSchPseudofunctor.comp catULift.{1} ⟶
      D.toSchPseudofunctor.comp catULift.{1})
    (L : StackInGroupoids.Hom (schemeStack C) D)
    (h : (k.app ⟨op C⟩).toFunctor.obj (ULiftHom.objUp ⟨⟨𝟙 C⟩⟩) ≅
      ULiftHom.objUp ((L.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩)) :
    Nonempty (k ≅ liftStrongTrans.{1} L) := by
  let k₀ : (schemeStack C).toSchPseudofunctor ⟶ D.toSchPseudofunctor :=
    unliftStrongTrans.{1} k
  let e : (k₀.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩ ≅
      (L.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩ :=
    { hom := h.hom.down
      inv := h.inv.down
      hom_inv_id := congrArg ULift.down h.hom_inv_id
      inv_hom_id := congrArg ULift.down h.inv_hom_id }
  let δ : k₀ ≅ L := (StackInGroupoids.yonedaEquiv C D).functor.preimageIso e
  exact ⟨liftUnliftStrongTransIso k ≪≫ liftStrongTransIso δ⟩

/-- A scheme representing a lifted two-fibre product yields a Cartesian square
and the prescribed value of its top arrow on every test point. -/
theorem exists_cartesian_from_lifted_family
    {W C : Scheme.{0}} {B D : StackInGroupoids.{0}} (π : W ⟶ C)
    (right : StackInGroupoids.Hom B D) (L : StackInGroupoids.Hom (schemeStack C) D)
    {U M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (c : (schemeStack C).toSchPseudofunctor.comp catULift.{1} ⟶ M)
    (p : U ⟶ M) (eU : U ⟶ B.toSchPseudofunctor.comp catULift.{1})
    (heU : ∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (cM : M ⟶ D.toSchPseudofunctor.comp catULift.{1})
    (hcM : ∀ T : Scheme.{0}, (cM.app ⟨op T⟩).toFunctor.IsEquivalence)
    (equiv : TauCeti.Stack.twoFiberProduct.{0, 1} c p ⟶
      (schemeStack W).toSchPseudofunctor.comp catULift.{1})
    (hequiv : ∀ T : Scheme.{0}, (equiv.app ⟨op T⟩).toFunctor.IsEquivalence)
    (e_right : p ≫ cM ≅ eU ≫ liftStrongTrans.{1} right)
    (e_bottom : c ≫ cM ≅ liftStrongTrans.{1} L)
    (hover : ∀ (T : Scheme.{0}) (x : (TauCeti.Stack.twoFiberProduct.{0, 1} c p).obj ⟨op T⟩),
      pt (yoneda.obj W) (T := T) (ULiftHom.objDown ((equiv.app ⟨op T⟩).toFunctor.obj x)) ≫ π =
        pt (yoneda.obj C) (T := T) (ULiftHom.objDown x.fst)) :
    ∃ g : StackInGroupoids.Hom (schemeStack W) B, IsTwoCartesian g (schemeStackMap π) right L ∧
      Nonempty (equiv ≫ liftStrongTrans.{1} g ≅ TauCeti.Stack.twoFiberProduct.snd c p ≫ eU) := by
  have : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, (equiv.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => hequiv T
  let E := equiv.equivalenceOfIsEquivalence
  let g_lift : (schemeStack W).toSchPseudofunctor.comp catULift.{1} ⟶
      B.toSchPseudofunctor.comp catULift.{1} :=
    E.inv ≫ TauCeti.Stack.twoFiberProduct.snd c p ≫ eU
  let g : StackInGroupoids.Hom (schemeStack W) B := unliftStrongTrans.{1} g_lift
  let e_snd : equiv ≫ liftStrongTrans.{1} g ≅ TauCeti.Stack.twoFiberProduct.snd c p ≫ eU :=
    Bicategory.whiskerLeftIso equiv (liftUnliftStrongTransIso g_lift).symm ≪≫
      (α_ equiv E.inv (TauCeti.Stack.twoFiberProduct.snd c p ≫ eU)).symm ≪≫
      Bicategory.whiskerRightIso E.unit.symm _ ≪≫ λ_ _
  have e_fst : equiv ≫ liftStrongTrans.{1} (schemeStackMap π) ≅
      TauCeti.Stack.twoFiberProduct.fst c p :=
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (by
          exact congrArg (fun f : T.as.unop ⟶ C =>
            ULiftHom.objUp.{1,1} (C := (schemeStack C).toSchPseudofunctor.obj T) ⟨⟨f⟩⟩) (hover T.as.unop x)))
        (fun _ => ULift.ext Discrete.hom_eq)))
      (fun {_ _} _ => by apply Cat.Hom₂.ext; ext _; exact ULift.ext Discrete.hom_eq)
  exact ⟨g, isTwoCartesian_of_lifted_twoFiberProduct_equiv g (schemeStackMap π)
    right L c p eU heU cM hcM equiv hequiv e_fst e_snd e_right e_bottom, ⟨e_snd⟩⟩

end HodgeAtoms.Stack

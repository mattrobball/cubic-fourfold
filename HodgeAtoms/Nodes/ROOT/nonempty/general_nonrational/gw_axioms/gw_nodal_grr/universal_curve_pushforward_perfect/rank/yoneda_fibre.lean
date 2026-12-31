module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Promote a scheme representation of a fibre to a bicategorical equivalence
respecting the base and a second scheme-valued morphism on the source. -/
theorem SpaceRep.exists_equivalent_fibre_of_yoneda {U M : StackInGroupoids.{0}}
    {D T Y : Scheme.{0}} {π : StackInGroupoids.Hom U M}
    {x : StackInGroupoids.Hom (schemeStack T) M}
    (R : SpaceRep π x) (F : StackInGroupoids.Hom U (schemeStack Y))
    (d : D ⟶ T) (f : D ⟶ Y) (i : R.space ≅ yoneda.obj D)
    (hd : ∀ (W : Scheme.{0}) (r : R.space.obj (op W)),
      i.hom.app (op W) r ≫ d = (R.objOf r).snd.down.as)
    (hf : ∀ (W : Scheme.{0}) (r : R.space.obj (op W)),
      i.hom.app (op W) r ≫ f =
        ((F.app ⟨op W⟩).toFunctor.obj (R.objOf r).fst).down.as) :
    ∃ e : Bicategory.Equivalence (schemeStack D).toSchPseudofunctor
        (twoFibreProductStack π x).toSchPseudofunctor,
      Nonempty (Cell(schemeStack D,schemeStack T;
        e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd π x),schemeStackMap d)) ∧
      Nonempty (Cell(schemeStack D,schemeStack Y;
        e.hom.vcomp ((TauCeti.Stack.twoFiberProduct.fst π x).vcomp F),schemeStackMap f)) := by
  let E : Bicategory.Equivalence (schemeStack D).toSchPseudofunctor
      (Pseudofunctor.ofPresheaf.{1} R.space) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := ofPresheafHom i.inv) (g := ofPresheafHom i.hom)
      ((Pseudofunctor.ofPresheafMapId _).symm ≪≫
        eqToIso (congrArg ofPresheafHom i.inv_hom_id.symm) ≪≫
        Pseudofunctor.ofPresheafMapComp i.inv i.hom)
      ((Pseudofunctor.ofPresheafMapComp i.hom i.inv).symm ≪≫
        eqToIso (congrArg ofPresheafHom i.hom_inv_id) ≪≫ Pseudofunctor.ofPresheafMapId _)
  let e := E.trans R.bicategoricalEquivalence
  have hi (W : Scheme.{0}) (l : W ⟶ D) : i.hom.app (op W) (i.inv.app (op W) l) = l := by
    change (i.inv.app (op W) ≫ i.hom.app (op W)) l = l
    rw [i.inv_hom_id_app]
    rfl
  have he (W : Scheme.{0}) (l : W ⟶ D) :
      (e.hom.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩ = R.objOf (i.inv.app (op W) l) := by
    rw [SpaceRep.objOf_eq]
    exact R.bicategoricalEquivalence_hom_app_obj (op W) ⟨⟨i.inv.app (op W) l⟩⟩
  refine ⟨e, ⟨eqToIso (schemeStackHom_eq_of_obj_eq _ _ ?_)⟩,
    ⟨eqToIso (schemeStackHom_eq_of_obj_eq _ _ ?_)⟩⟩
  · intro W l
    change ((e.hom.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩).snd.down.as = l ≫ d
    rw [he, ← hd, hi]
  · intro W l
    change ((F.app ⟨op W⟩).toFunctor.obj
      ((e.hom.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩).fst).down.as = l ≫ f
    rw [he, ← hf, hi]

end HodgeAtoms.Stack

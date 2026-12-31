module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme model of the pullback of a chart inherits the chart property,
with the indicated object on every test. -/
@[blueprint "HodgeAtoms.Stack.insertion_pullback_chart"]
theorem insertion_pullback_chart {U M : StackInGroupoids.{0}}
    {D T : Scheme.{0}} {π : StackInGroupoids.Hom U M}
    {x : StackInGroupoids.Hom (schemeStack T) M}
    (R : SpaceRep π x) (i : R.space ≅ yoneda.obj D)
    {P : MorphismProperty Scheme.{0}} (hx : IsRepresentableWith (HoldsViaSome P) x) :
    ∃ f : StackInGroupoids.Hom (schemeStack D) U,
      IsRepresentableWith (HoldsViaSome P) f ∧
      ∀ (W : Scheme.{0}) (l : W ⟶ D),
        (f.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩ = (R.objOf (i.inv.app (op W) l)).fst := by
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
  let g : StackInGroupoids.Hom (twoFibreProductStack π x) U :=
    TauCeti.Stack.twoFiberProduct.fst π x
  have hg : IsRepresentableWith (HoldsViaSome P) g :=
    twoFibreProductFst_isRepresentableWith (X' := U) (S' := M) (F' := schemeStack T) π x hx
  refine ⟨e.hom.vcomp g, ?_, ?_⟩
  · have he : ∀ a, (e.hom.app a).toFunctor.IsEquivalence := by
      rintro ⟨b⟩
      have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
      have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
      apply Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
      · simpa using CategoryTheory.Cat.Hom.toNatIso η
      · simpa using CategoryTheory.Cat.Hom.toNatIso ε
    refine ⟨(schemeStack D).isGroupoid, U.isGroupoid, fun V t => ?_⟩
    obtain ⟨A,hA⟩ := hg.2.2 V t
    obtain ⟨B,j,hj⟩ := exists_spaceRep_vcomp_of_isEquivalence
      (F := schemeStack D) (G := twoFibreProductStack π x) (H := U) e.hom g he A
    exact ⟨B, holdsViaSome_of_iso_over j.symm ((congrArg (j.inv ≫ ·) hj).trans (j.inv_hom_id_assoc _)) hA⟩
  · intro W l
    have h : (e.hom.app ⟨op W⟩).toFunctor.obj ⟨⟨l⟩⟩ = R.objOf (i.inv.app (op W) l) := by
      rw [SpaceRep.objOf_eq]
      exact R.bicategoricalEquivalence_hom_app_obj (op W) ⟨⟨i.inv.app (op W) l⟩⟩
    exact congrArg (fun a => a.fst) h

end HodgeAtoms.Stack

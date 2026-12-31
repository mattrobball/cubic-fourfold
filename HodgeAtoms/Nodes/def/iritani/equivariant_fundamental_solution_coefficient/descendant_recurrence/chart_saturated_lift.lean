module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

open Limits

/-- Membership of the source component descends from one étale presentation. -/
theorem chart_saturated_lift {Y Q : StackInGroupoids.{0}}
    {k : StackInGroupoids.Hom Y Q} {B : Scheme.{0}}
    {t : StackInGroupoids.Hom (schemeStack B) Q} (V : ClosedSubstack Y)
    (R : SpaceRep k t) (π : EtalePresentation R.space)
    (h : V.objects.prop ⟨op π.U⟩ (R.objOf (yonedaEquiv π.a)).fst)
    (b : Scheme.{0}ᵒᵖ)
    (d : CategoricalPullback (k.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    V.objects.prop ⟨b⟩ d.fst := by
  let s : yoneda.obj b.unop ⟶ R.space := yonedaEquiv.symm (R.pointOf d)
  obtain ⟨W, w, v, hw, hs, he⟩ := π.exists_etale_surjective_lift s
  refine V.prop_of_fppf_sieve (T := b.unop) d.fst _ (generate_singleton_mem_fppf w) ?_
  rintro T f ⟨_, g, _, hg, rfl⟩
  cases hg
  have heq : R.space.map (g ≫ v).op (yonedaEquiv π.a) =
      R.space.map (g ≫ w).op (R.pointOf d) := by
    have e := NatTrans.congr_app he (op T)
    have hh := ConcreteCategory.congr_hom e (show (yoneda.obj W).obj (op T) from g)
    change π.a.app (op T) (g ≫ v) = _ at hh
    rw [← yonedaEquiv.symm_apply_apply π.a] at hh
    exact hh
  have hpt : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{1,0} k t (g ≫ v).op).obj
      (R.objOf (yonedaEquiv π.a))) =
      R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{1,0} k t (g ≫ w).op).obj d) := by
    rw [R.pointOf_restrict, R.pointOf_restrict, R.pointOf_objOf, heq]
  obtain ⟨e⟩ := R.pointOf_eq_iff.mp hpt
  have := Y.isGroupoid T
  let heiso : IsIso e.hom.fst := IsGroupoid.all_isIso _
  have := V.isClosedUnderMapObj
  have := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
  exact (V.objects.prop ⟨op T⟩).prop_of_iso (@asIso _ _ _ _ e.hom.fst heiso)
    (Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj V.objects h (g ≫ v).op.toLoc)

end HodgeAtoms.Stack

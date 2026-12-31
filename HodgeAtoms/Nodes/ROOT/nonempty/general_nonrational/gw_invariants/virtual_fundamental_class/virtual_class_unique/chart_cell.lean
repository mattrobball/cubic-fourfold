module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.prestable_sections

public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Sch" X:max => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- Represent a chart cell by a morphism to the space of pairs of base
points with an isomorphism, evaluated on each test scheme. -/
theorem chart_cell_pointOf {X S : Scheme.{0}} {B : StackInGroupoids.{0}}
    (f : X ⟶ S) (a b : Sch S ⟶ St B)
    (e : (schemeStackMap f ≫ a : Sch X ⟶ St B) ≅ schemeStackMap f ≫ b)
    (R : SpaceRep a b) :
    ∃ z : yoneda.obj X ⟶ R.space, z ≫ R.toBase = yoneda.map f ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ X),
        yonedaEquiv (yoneda.map t ≫ z) = R.pointOf (b := op T)
          (( (TauCeti.Stack.twoFiberProduct.lift a b (schemeStackMap f) (schemeStackMap f) e).app
              ⟨op T⟩).toFunctor.obj (schemePt t)) := by
  let c := TauCeti.Stack.twoFiberProduct.lift a b (schemeStackMap f) (schemeStackMap f) e
  let y := (c.app ⟨op X⟩).toFunctor.obj (schemePt (𝟙 X))
  let z : yoneda.obj X ⟶ R.space := yonedaEquiv.symm (R.pointOf (b := op X) y)
  refine ⟨z, ?_, ?_⟩
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, show yonedaEquiv z = _ from yonedaEquiv.apply_symm_apply _,
      SpaceRep.toBase_app]
    obtain ⟨i⟩ := R.objOf_pointOf_iso (b := op X) y
    have h := i.hom.snd
    change _ ⟶ ((schemeStackMap f).app ⟨op X⟩).toFunctor.obj (schemePt (𝟙 X)) at h
    rw [schemeStackMap_obj_schemePt, Category.id_comp] at h
    erw [eq_schemePt_objEquiv (V := S) (op X) (R.objOf (b := op X) (R.pointOf y)).snd] at h
    exact (eq_of_hom_schemePt h).trans (Category.id_comp f).symm
  · intro T t
    rw [← yonedaEquiv_naturality]
    dsimp only [z]
    rw [Equiv.apply_symm_apply, ← R.pointOf_objOf (b := op T) (R.space.map _ _)]
    apply R.pointOf_eq_iff.mpr
    dsimp only [y]
    rw [schemePt_eq_mk, schemePt_eq_mk]
    exact R.objOf_map_pointOf_app_iso c t

/-- Naturality along the base of a prestable chart can be tested on
geometric points when the chart base is locally of finite type. -/
theorem prestable_chart_cell_spread {X S : Scheme.{0}} {B : StackInGroupoids.{0}}
    (hB : IsAlgebraicStack B) {K : Type} [Field K] [IsAlgClosed K] (s : S ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (f : X ⟶ S) [PrestableFamily f] (a b : Sch S ⟶ St B)
    (e : (schemeStackMap f ≫ a : Sch X ⟶ St B) ≅ schemeStackMap f ≫ b)
    (hp : ∀ (k : Type) [Field k] [IsAlgClosed k] (x y : Spec (.of k) ⟶ X),
      let T := LocallyDiscrete.mk (op (Spec (.of k)))
      ∀ i : ((schemeStackMap f).app T).toFunctor.obj (schemePt x) ⟶
          ((schemeStackMap f).app T).toFunctor.obj (schemePt y),
        (a.app T).toFunctor.map i ≫ (e.hom.as.app T).toNatTrans.app (schemePt y) =
          (e.hom.as.app T).toNatTrans.app (schemePt x) ≫ (b.app T).toFunctor.map i)
    {T : Scheme.{0}} (x y : T ⟶ X) (hxy : x ≫ f = y ≫ f)
    (i : ((schemeStackMap f).app ⟨op T⟩).toFunctor.obj (schemePt x) ⟶
      ((schemeStackMap f).app ⟨op T⟩).toFunctor.obj (schemePt y)) :
    (a.app ⟨op T⟩).toFunctor.map i ≫ (e.hom.as.app ⟨op T⟩).toNatTrans.app (schemePt y) =
      (e.hom.as.app ⟨op T⟩).toNatTrans.app (schemePt x) ≫ (b.app ⟨op T⟩).toFunctor.map i := by
  obtain ⟨R, _⟩ := (hB.diagonal S a).2.2 S b
  obtain ⟨z, hz, ev⟩ := chart_cell_pointOf f a b e R
  have he : yoneda.map x ≫ z = yoneda.map y ≫ z := by
    refine prestable_geometric_pair_eq s f R.isAlgebraicSpace (R.toBase ≫ yoneda.map s)
      z (by rw [← Category.assoc, hz, yoneda.map_comp]) ?_ x y hxy
    intro k hk ha u v h
    apply yonedaEquiv.injective
    rw [ev u, ev v]
    apply R.pointOf_eq_iff.mpr
    have eq : ((schemeStackMap f).app ⟨op (Spec (.of k))⟩).toFunctor.obj (schemePt u) =
        ((schemeStackMap f).app ⟨op (Spec (.of k))⟩).toFunctor.obj (schemePt v) := by
      rw [schemeStackMap_obj_schemePt, schemeStackMap_obj_schemePt, h]
    exact ⟨Limits.CategoricalPullback.mkIso (eqToIso eq) (eqToIso eq) (hp k u v (eqToHom eq))⟩
  have h := congrArg (fun k => yonedaEquiv k) he
  rw [ev x, ev y] at h
  obtain ⟨c⟩ := R.pointOf_eq_iff.mp h
  have hc := c.hom.w
  rw [schemeFibre_hom_ext c.hom.fst i, schemeFibre_hom_ext c.hom.snd i] at hc
  exact hc

end HodgeAtoms.Stack

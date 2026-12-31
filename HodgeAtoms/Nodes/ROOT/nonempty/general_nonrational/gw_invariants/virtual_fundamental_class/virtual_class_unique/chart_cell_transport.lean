module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_artin_constant
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory.Bicategory
local notation "Sch" X:max => StackInGroupoids.toSchPseudofunctor (schemeStack X)

theorem chart_cell_transport
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} (d : D ⟶ Spec (.of K))
    {B : StackInGroupoids.{0}}
    (a b : St (schemeStack (Spec (.of K))) ⟶ St B)
    (c : (schemeStackMap d ≫ a : St (schemeStack D) ⟶ St B) ≅ schemeStackMap d ≫ b)
    (R : SpaceRep a b) (z : yoneda.obj D ⟶ R.space)
    (ev : ∀ {T : Scheme.{0}} (t : T ⟶ D),
      yonedaEquiv (yoneda.map t ≫ z) = R.pointOf (b := op T)
        (((TauCeti.Stack.twoFiberProduct.lift a b (schemeStackMap d) (schemeStackMap d) c).app
          ⟨op T⟩).toFunctor.obj (schemePt t)))
    {X : Scheme.{0}} (k : X ⟶ D) (G : Sch X ⟶ Sch (Spec (.of K)))
    (h : schemeStackMap k ≫ schemeStackMap d = G) :
    ∃ e : G ≫ a ≅ G ≫ b, ∀ {T : Scheme.{0}} (t : T ⟶ X),
      yonedaEquiv (yoneda.map (t ≫ k) ≫ z) = R.pointOf (b := op T)
        (((TauCeti.Stack.twoFiberProduct.lift a b G G e).app
          ⟨op T⟩).toFunctor.obj (schemePt t)) := by
  subst G
  let u : Sch X ⟶ Sch D := schemeStackMap k
  let g : Sch D ⟶ Sch (Spec (.of K)) := schemeStackMap d
  let e := (α_ u g a) ≪≫ whiskerLeftIso u c ≪≫ (α_ u g b).symm
  refine ⟨e, ?_⟩
  intro T t
  rw [ev, ← schemeStackMap_obj_schemePt]
  apply R.pointOf_eq_iff.mpr
  refine ⟨Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
  change (a.app ⟨op T⟩).toFunctor.map (𝟙 _) ≫
      (𝟙 _ ≫ (c.hom.as.app ⟨op T⟩).toNatTrans.app ((u.app ⟨op T⟩).toFunctor.obj (schemePt t)) ≫ 𝟙 _) =
    (c.hom.as.app ⟨op T⟩).toNatTrans.app ((u.app ⟨op T⟩).toFunctor.obj (schemePt t)) ≫ (b.app ⟨op T⟩).toFunctor.map (𝟙 _)
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    Category.comp_id]

end HodgeAtoms.Stack

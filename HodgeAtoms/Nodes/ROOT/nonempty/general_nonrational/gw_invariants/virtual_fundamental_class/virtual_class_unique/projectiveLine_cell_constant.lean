module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projectiveLine_from_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.nilpotent_test_near
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projectiveLine_translation_test
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

open TauCeti.AlgebraicGeometry.Spaces

theorem projectiveLine_cell_constant
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} (d : D ⟶ Spec (.of K))
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B)
    (a b : St (schemeStack (Spec (.of K))) ⟶ St B)
    (c : (schemeStackMap d ≫ a : St (schemeStack D) ⟶ St B) ≅ schemeStackMap d ≫ b)
    (j : projectiveLine K ⟶ D) (r : Spec (.of K) ⟶ Spec (.of K))
      (hj : j ≫ d = (projectiveLine K ↘ Spec (.of K)) ≫ r)
      (u v : Spec (.of K) ⟶ projectiveLine K)
      (hu : u ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (hv : v ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) :
    let T := LocallyDiscrete.mk (op (Spec (.of K)))
    ∀ i : ((schemeStackMap d).app T).toFunctor.obj (schemePt (u ≫ j)) ⟶
      ((schemeStackMap d).app T).toFunctor.obj (schemePt (v ≫ j)),
      (a.app T).toFunctor.map i ≫ (c.hom.as.app T).toNatTrans.app (schemePt (v ≫ j)) =
        (c.hom.as.app T).toNatTrans.app (schemePt (u ≫ j)) ≫ (b.app T).toFunctor.map i := by
  obtain ⟨R, _⟩ := (hB.diagonal _ a).2.2 _ b
  obtain ⟨z, _, ev⟩ := chart_cell_pointOf d a b c R
  have he : yoneda.map u ≫ yoneda.map j ≫ z = yoneda.map v ≫ yoneda.map j ≫ z := by
    refine projectiveLine_from_origin _ ?_ u v hu hv
    intro e he o
    let p := projectiveLine K ↘ Spec (.of K)
    have ho : o ≫ p = 𝟙 _ := by
      dsimp only [o, p]
      rw [projectiveLine.polynomialPoint_over]
      exact Spec.map_id _
    refine nilpotent_test_near p R.isAlgebraicSpace _ _ o ho ?_
    intro Y l hl hn x hx
    have ht := projectiveLine_translation_test d hB a b c (e.hom ≫ j) r
      (by rw [Category.assoc, hj, ← Category.assoc, he]) R z ev Y l hn x hx
    rw [yoneda.map_comp e.hom j, Category.assoc] at ht
    exact ht
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc] at he
  have h := congrArg (fun k => yonedaEquiv k) he
  rw [ev, ev] at h
  obtain ⟨w⟩ := R.pointOf_eq_iff.mp h
  intro T i
  have hc := w.hom.w
  rw [schemeFibre_hom_ext w.hom.fst i, schemeFibre_hom_ext w.hom.snd i] at hc
  exact hc

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

/-- Lift two prescribed chart points, with their isomorphism, to a scheme chart of the
fibre product. Both projections recover the original points on the cover. -/
theorem coneSpecialization_pairCover {G : SchPseudofunctor.{0}} {C D T : Scheme.{0}}
    (L : (schemeStack C).toSchPseudofunctor ⟶ G)
    (A : (schemeStack D).toSchPseudofunctor ⟶ G)
    (P : MorphismProperty Scheme.{0})
    (hL : IsRepresentableWith (HoldsViaSome P) L)
    (x : T ⟶ C) (y : T ⟶ D)
    (e : (L.app ⟨op T⟩).toFunctor.obj (schemePt x) ≅
      (A.app ⟨op T⟩).toFunctor.obj (schemePt y)) :
    let z : (twoFiberProduct.{1, 0} L A).obj ⟨op T⟩ := ⟨schemePt x, schemePt y, e⟩
    ∃ (V : Scheme.{0}) (h : V ⟶ D) (_ : P h) (s : V ⟶ C)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) A → Etale s)
      (c : sm(s) ≫ L ≅ sm(h) ≫ A)
      (Y : Scheme.{0}) (q : Y ⟶ T) (w : Y ⟶ V), Etale q ∧ Surjective q ∧
      w ≫ s = q ≫ x ∧ w ≫ h = q ≫ y ∧
      Nonempty ((twoFiberProduct.map.{1, 0} L A q.op).obj z ≅
        ((twoFiberProduct.lift.{1, 0} L A sm(s) sm(h) c).app ⟨op Y⟩).toFunctor.obj (schemePt w)) := by
  intro z
  obtain ⟨V, h, ph, s, es, c, cov⟩ := coneSpecialization_pairAtlas L A P hL
  obtain ⟨Y, q, w, eq, sur, ⟨a⟩⟩ := cov z
  refine ⟨V, h, ph, s, es, c, Y, q, w, eq, sur, ?_, ?_, ⟨a⟩⟩
  · have l : ((schemeStack C).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (schemePt x) ⟶
        ((HodgeAtoms.schemeStackMap s).app ⟨op Y⟩).toFunctor.obj (schemePt w) := a.hom.fst
    rw [schemePt_map, schemeStackMap_obj_schemePt] at l
    exact (eq_of_hom_schemePt l).symm
  · have l : ((schemeStack D).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (schemePt y) ⟶
        ((HodgeAtoms.schemeStackMap h).app ⟨op Y⟩).toFunctor.obj (schemePt w) := a.hom.snd
    rw [schemePt_map, schemeStackMap_obj_schemePt] at l
    exact (eq_of_hom_schemePt l).symm

end HodgeAtoms.Stack

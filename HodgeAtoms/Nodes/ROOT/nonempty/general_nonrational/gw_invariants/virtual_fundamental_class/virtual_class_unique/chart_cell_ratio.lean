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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell_transport
public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory.Bicategory
local notation "Sch" X:max => StackInGroupoids.toSchPseudofunctor (schemeStack X)

theorem chart_cell_ratio
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} (d : D ⟶ Spec (.of K))
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B)
    (a b : St (schemeStack (Spec (.of K))) ⟶ St B)
    (c : (schemeStackMap d ≫ a : St (schemeStack D) ⟶ St B) ≅ schemeStackMap d ≫ b)
    (R : SpaceRep a b) (z : yoneda.obj D ⟶ R.space)
    (ev : ∀ {T : Scheme.{0}} (t : T ⟶ D),
      yonedaEquiv (yoneda.map t ≫ z) = R.pointOf (b := op T)
        (((TauCeti.Stack.twoFiberProduct.lift a b (schemeStackMap d) (schemeStackMap d) c).app
          ⟨op T⟩).toFunctor.obj (schemePt t)))
    {X : Scheme.{0}} (k k' : X ⟶ D) (q : X ⟶ Spec (.of K))
    (hk : k ≫ d = q) (hk' : k' ≫ d = q) :
    ∃ (Z : SchemePresheaf.{0}) (_ : IsAlgebraicSpace Z) (w : yoneda.obj X ⟶ Z),
      ∀ {T : Scheme.{0}} (t t' : T ⟶ X), t ≫ q = t' ≫ q → t ≫ k = t ≫ k' →
        (yoneda.map t ≫ w = yoneda.map t' ≫ w ↔
          yoneda.map (t' ≫ k) ≫ z = yoneda.map (t' ≫ k') ≫ z) := by
  let G : Sch X ⟶ Sch (Spec (.of K)) := schemeStackMap q
  have H (g : X ⟶ D) (h : g ≫ d = q) :
      (schemeStackMap g ≫ schemeStackMap d : Sch X ⟶ Sch (Spec (.of K))) = G :=
    (schemeStackMap_comp_eq g d).symm.trans (congrArg schemeStackMap h)
  obtain ⟨e, he⟩ := chart_cell_transport d a b c R z ev k G (H k hk)
  obtain ⟨e', he'⟩ := chart_cell_transport d a b c R z ev k' G (H k' hk')
  obtain ⟨Q, _⟩ := (hB.diagonal _ a).2.2 _ a
  obtain ⟨w, _, hw⟩ := chart_cell_pointOf q a a (e ≪≫ e'.symm) Q
  refine ⟨Q.space, Q.isAlgebraicSpace, w, ?_⟩
  intro T t t' ht ht'
  let U := LocallyDiscrete.mk (op T)
  have valEq (r : T ⟶ X) :
      yoneda.map (r ≫ k) ≫ z = yoneda.map (r ≫ k') ≫ z ↔
        (e.hom.as.app U).toNatTrans.app (schemePt r) =
          (e'.hom.as.app U).toNatTrans.app (schemePt r) := by
    erw [← (yonedaEquiv (X := T) (F := R.space)).injective.eq_iff, he, he', R.pointOf_eq_iff (b := op T)]
    constructor
    · rintro ⟨i⟩
      have h := i.hom.w
      erw [schemeFibre_hom_ext i.hom.fst (𝟙 _), schemeFibre_hom_ext i.hom.snd (𝟙 _),
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
      exact h.symm
    · intro h
      refine ⟨Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
      change (a.app U).toFunctor.map (𝟙 _) ≫ (e'.hom.as.app U).toNatTrans.app (schemePt r) =
        (e.hom.as.app U).toNatTrans.app (schemePt r) ≫ (b.app U).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, h]
  let app (δ : G ≫ a ≅ G ≫ b) : (G ≫ a).app U ≅ (G ≫ b).app U :=
    ⟨δ.hom.as.app U, δ.inv.as.app U, congrArg (fun m => m.as.app U) δ.hom_inv_id,
      congrArg (fun m => m.as.app U) δ.inv_hom_id⟩
  let E (r : T ⟶ X) := ((Cat.Hom.toNatIso (app e)).app (schemePt r))
  let F (r : T ⟶ X) := ((Cat.Hom.toNatIso (app e')).app (schemePt r))
  have h0 : (E t).hom ≫ (F t).inv = 𝟙 _ := by
    have h : (E t).hom = (F t).hom := (valEq t).mp (by rw [ht'])
    rw [h, Iso.hom_inv_id]
  have eq : (G.app U).toFunctor.obj (schemePt t) = (G.app U).toFunctor.obj (schemePt t') := by
    dsimp only [G, U]
    rw [schemeStackMap_obj_schemePt, schemeStackMap_obj_schemePt, ht]
  let i := eqToIso eq
  erw [valEq, ← (yonedaEquiv (X := T) (F := Q.space)).injective.eq_iff, hw, hw, Q.pointOf_eq_iff (b := op T)]
  constructor
  · rintro ⟨j⟩
    have h := j.hom.w
    erw [schemeFibre_hom_ext j.hom.fst i.hom, schemeFibre_hom_ext j.hom.snd i.hom] at h
    change (a.app U).toFunctor.map i.hom ≫ (E t').hom ≫ (F t').inv =
      ((E t).hom ≫ (F t).inv) ≫ (a.app U).toFunctor.map i.hom at h
    erw [h0, Category.id_comp] at h
    have h1 := (cancel_epi ((a.app U).toFunctor.map i.hom)).mp
      (h.trans (Category.comp_id _).symm)
    exact (Iso.comp_inv_eq _).mp h1 |>.trans (Category.id_comp _)
  · intro h
    refine ⟨Limits.CategoricalPullback.mkIso i i ?_⟩
    change (E t').hom = (F t').hom at h
    change (a.app U).toFunctor.map i.hom ≫ (E t').hom ≫ (F t').inv =
      ((E t).hom ≫ (F t).inv) ≫ (a.app U).toFunctor.map i.hom
    erw [h, Iso.hom_inv_id, h0, Category.id_comp, Category.comp_id]
    rfl

end HodgeAtoms.Stack

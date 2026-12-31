module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- The canonical transition between iterated restrictions is a map over
the original total space and over the common test scheme. -/
@[blueprint "HodgeAtoms.Stack.expansion_descent_projection"]
theorem expansion_descent_projection {n : ℕ} {S : Scheme.{u}} {ι : Type*}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S) (X : Family n S)
    {T : Scheme.{u}} {i j : ι} (f : T ⟶ U i) (g : T ⟶ U j) (q : T ⟶ S)
    (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
    let F := markedCurveStack.{u} n
    let A := (F.map (p i).op.toLoc).toFunctor.obj X
    let B := (F.map (p j).op.toLoc).toFunctor.obj X
    let m := (familyHom (((F.toDescentData p).obj X).hom q f g hf hg)).left.hom
    m ≫ pullback.fst (familyOf B).space.hom.hom (yoneda.map g) ≫
      pullback.fst (familyOf X).space.hom.hom (yoneda.map (p j)) =
      pullback.fst (familyOf A).space.hom.hom (yoneda.map f) ≫
      pullback.fst (familyOf X).space.hom.hom (yoneda.map (p i)) ∧
    m ≫ pullback.snd (familyOf B).space.hom.hom (yoneda.map g) =
      pullback.snd (familyOf A).space.hom.hom (yoneda.map f) := by
  intro F A B m
  constructor
  · have step {I J K : Family n T} (a : I ≅ J) (b : I ≅ K) (d : J ⟶ K)
        (hd : d = a.inv ≫ b.hom) {W : Scheme.{u}ᵒᵖ ⥤ Type u}
        {x : (familyOf I).space.left.obj ⟶ W}
        {y : (familyOf J).space.left.obj ⟶ W}
        {z : (familyOf K).space.left.obj ⟶ W}
        (ha : (familyHom a.hom).left.hom ≫ y = x)
        (hb : (familyHom b.hom).left.hom ≫ z = x) :
        (familyHom d).left.hom ≫ z = y := by
      rw [hd, familyHom_comp_left_hom_aux, Category.assoc, hb, ← ha,
        ← Category.assoc, ← familyHom_comp_left_hom_aux, a.inv_hom_id,
        familyHom_id_left_hom_aux, Category.id_comp]
    have leg : ∀ (r : T ⟶ S) {V : Scheme.{u}} (u : V ⟶ S) (v : T ⟶ V) (h : v ≫ u = r),
        (familyHom ((markedCurveStack n).compIso u.op v.op r.op (by rw [← op_comp, h]) X).hom).left.hom ≫
          pullback.fst (familyOf (((markedCurveStack n).map u.op.toLoc).toFunctor.obj X)).space.hom.hom (yoneda.map v) ≫
          pullback.fst (familyOf X).space.hom.hom (yoneda.map u) =
          pullback.fst (familyOf X).space.hom.hom (yoneda.map r) := by
      intro r V u v h
      subst r
      exact familyHom_mapCompHom_fst n u v _ rfl rfl X
    exact step (F.compIso (p i).op f.op q.op (by rw [← op_comp, hf]) X)
      (F.compIso (p j).op g.op q.op (by rw [← op_comp, hg]) X) _
      (Pseudofunctor.DescentData.toDescentData_obj_hom q f g hf hg)
      (leg q (p i) f hf) (leg q (p j) g hg)
  · exact congrArg InducedCategory.Hom.hom
      (familyHom (((F.toDescentData p).obj X).hom q f g hf hg)).w

end HodgeAtoms.Stack

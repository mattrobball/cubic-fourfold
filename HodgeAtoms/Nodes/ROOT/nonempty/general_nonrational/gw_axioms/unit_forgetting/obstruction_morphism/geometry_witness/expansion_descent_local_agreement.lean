module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_descent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_pullback_agreement

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- Local contraction maps transported to a descended family agree on
any two lifts of the same test through the cover. -/
@[blueprint "HodgeAtoms.Stack.expansion_descent_local_agreement"]
theorem expansion_descent_local_agreement {n : ℕ} {S : Scheme.{u}} {ι : Type*}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S) (X : Family n S)
    (Y : ∀ i, Family n (U i)) {W : Scheme.{u}ᵒᵖ ⥤ Type u}
    (r : ∀ i, (familyOf (Y i)).space.left.obj ⟶ W)
    (e : ∀ i, ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X ≅ Y i)
    {T : Scheme.{u}} {i j : ι} (f : T ⟶ U i) (g : T ⟶ U j) (q : T ⟶ S)
    (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
    let F := markedCurveStack.{u} n
    ∀ (m : (F.map f.op.toLoc).toFunctor.obj (Y i) ⟶ (F.map g.op.toLoc).toFunctor.obj (Y j)),
    (familyHom m).left.hom ≫ pullback.fst (familyOf (Y j)).space.hom.hom (yoneda.map g) ≫ r j =
        pullback.fst (familyOf (Y i)).space.hom.hom (yoneda.map f) ≫ r i →
    (F.map f.op.toLoc).toFunctor.map (e i).hom ≫ m =
        ((F.toDescentData p).obj X).hom q f g hf hg ≫
          (F.map g.op.toLoc).toFunctor.map (e j).hom →
    let π := (familyOf X).space.hom.hom
    ∀ (x : yoneda.obj T ⟶ pullback π (yoneda.map (p i)))
      (y : yoneda.obj T ⟶ pullback π (yoneda.map (p j))),
      x ≫ pullback.snd _ _ = yoneda.map f →
      y ≫ pullback.snd _ _ = yoneda.map g →
      x ≫ pullback.fst _ _ = y ≫ pullback.fst _ _ →
      x ≫ (familyHom (e i).hom).left.hom ≫ r i =
        y ≫ (familyHom (e j).hom).left.hom ≫ r j := by
  intro F m hm he π x y hx hy hxy
  let d := ((F.toDescentData p).obj X).hom q f g hf hg
  have pr := expansion_descent_projection p X f g q hf hg
  refine expansion_pullback_agreement π (yoneda.map (p i)) (yoneda.map (p j))
    (yoneda.map f) (yoneda.map g) _ _ (familyHom d).left.hom pr.1 pr.2 ?_ x y (𝟙 _)
    (hx.trans (Category.id_comp _).symm) (hy.trans (Category.id_comp _).symm) hxy
  have step {A B C D L N Z : Scheme.{u}ᵒᵖ ⥤ Type u}
      (a : A ⟶ B) (b : C ⟶ D) (c : A ⟶ C) (k : B ⟶ D)
      (p : A ⟶ L) (q : C ⟶ N) (t : L ⟶ Z) (u : N ⟶ Z)
      (v : B ⟶ Z) (w : D ⟶ Z)
      (ha : a ≫ v = p ≫ t) (hb : b ≫ w = q ≫ u)
      (hk : k ≫ w = v) (hc : a ≫ k = c ≫ b) :
      c ≫ q ≫ u = p ≫ t := by
    rw [← hb, ← Category.assoc, ← hc, Category.assoc, hk, ha]
  have E := congrArg (fun k => (familyHom k).left.hom) he
  have E' := (familyHom_comp_left_hom_aux ((F.map f.op.toLoc).toFunctor.map (e i).hom) m).symm.trans
    (E.trans (familyHom_comp_left_hom_aux d ((F.map g.op.toLoc).toFunctor.map (e j).hom)))
  refine step _ _ _ _ _ _ _ _ _ _ ?_ ?_ hm E'
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ r i)
      (familyHom_restrict_fst n f (e i).hom)).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ r j)
      (familyHom_restrict_fst n g (e j).hom)).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack

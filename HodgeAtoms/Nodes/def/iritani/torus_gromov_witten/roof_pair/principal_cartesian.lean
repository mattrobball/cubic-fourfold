module

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.factor
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A square above two schemes is cartesian if, with a principal coordinate
fixed, arrows lift uniquely and every object has a lift. -/
theorem isTwoCartesian_of_principalCover {U W B : Scheme.{0}} (π : U ⟶ W)
    [Surjective π] [Flat π] [LocallyOfFinitePresentation π]
    {M N : StackInGroupoids.{0}} (f : StackInGroupoids.Hom M N)
    (p : StackInGroupoids.Hom M (schemeStack W))
    (q : StackInGroupoids.Hom N (schemeStack B)) (b : W ⟶ B)
    (e : (f ≫ q : M.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
      p ≫ schemeStackMap b)
    (hom : ∀ (V : Scheme.{0}) (x y : M.toSchPseudofunctor.obj ⟨op V⟩) (u : V ⟶ U),
      ((p.app ⟨op V⟩).toFunctor.obj x).down.as = u ≫ π →
      ((p.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π →
      Function.Bijective (fun m : x ⟶ y => (f.app ⟨op V⟩).toFunctor.map m))
    (obj : ∀ (V : Scheme.{0}) (y : N.toSchPseudofunctor.obj ⟨op V⟩) (u : V ⟶ U),
      ((q.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π ≫ b →
      ∃ x : M.toSchPseudofunctor.obj ⟨op V⟩,
        ((p.app ⟨op V⟩).toFunctor.obj x).down.as = u ≫ π ∧
        Nonempty ((f.app ⟨op V⟩).toFunctor.obj x ≅ y)) :
    IsTwoCartesianWithCell q (schemeStackMap b) f p e := by
  let g := schemeStackMap b
  let D := StackInGroupoids.twoFiberProduct q g
  let L : M.toSchPseudofunctor ⟶ D.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} q g f p e
  let r : D.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1,0} q g
  have : M.toSchPseudofunctor.IsStack Scheme.fppfTopology := M.isStack
  have : D.toSchPseudofunctor.IsStack Scheme.fppfTopology := D.isStack
  have hl : ∀ V : Scheme.{0}, (L.app ⟨op V⟩).toFunctor.IsEquivalence := by
    refine isEquivalence_of_principalCover π L p r (eqToIso (twoFiberProductLift_snd q g f p e)) ?_ ?_
    · intro V x y u hx hy
      obtain ⟨hi,hs⟩ := hom V x y u hx hy
      constructor
      · intro a c h
        apply hi
        exact congrArg (fun m => m.fst) h
      · intro m
        obtain ⟨a,ha⟩ := hs m.fst
        exact ⟨a, CategoricalPullback.hom_ext ha
          (Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _)⟩
    · intro V y u hu
      change y.snd.down.as = u ≫ π at hu
      have hy : ((q.app ⟨op V⟩).toFunctor.obj y.fst).down.as = u ≫ π ≫ b := by
        rw [← Category.assoc, ← hu]
        exact Discrete.eq_of_hom (X := ((q.app ⟨op V⟩).toFunctor.obj y.fst).down)
          (Y := Discrete.mk (y.snd.down.as ≫ b)) y.iso.hom
      obtain ⟨x,hx,⟨i⟩⟩ := obj V y.fst u hy
      let j : (p.app ⟨op V⟩).toFunctor.obj x ≅ y.snd := schemeStack_iso_mk (hx.trans hu.symm)
      let m : (L.app ⟨op V⟩).toFunctor.obj x ⟶ y :=
        ⟨i.hom,j.hom,Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _⟩
      have := D.isGroupoid V
      exact ⟨x,⟨asIso m⟩⟩
  exact IsTwoCartesianWithCell.of_square ⟨N.isGroupoid, (schemeStack B).isGroupoid, (schemeStack W).isGroupoid,
    M.toSchPseudofunctor, f, p, e, fun V => by
      have he : Pseudofunctor.StrongTrans.isoApp e ⟨V⟩ =
          { hom := e.hom.as.app ⟨V⟩
            inv := e.inv.as.app ⟨V⟩
            hom_inv_id := congrArg (fun m => m.as.app ⟨V⟩) e.hom_inv_id
            inv_hom_id := congrArg (fun m => m.as.app ⟨V⟩) e.inv_hom_id } :=
        Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨V⟩)
      rw [he]
      exact hl V.unop⟩ rfl HEq.rfl HEq.rfl HEq.rfl

end HodgeAtoms.Stack

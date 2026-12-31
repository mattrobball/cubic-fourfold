module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_eval
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory


open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
/-- Two-cells from a disjoint union of schemes are determined freely
by their restrictions to all components. -/
theorem bigJFixed_coproduct_cell (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u}) (x y : (schemeStack (∐ U)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    Function.Bijective (fun f : x ⟶ y => fun i => Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap (Limits.Sigma.ι U i)) f) := by
  let E := (StackInGroupoids.yonedaEquiv (∐ U) X).functor
  let D := fun i => (StackInGroupoids.yonedaEquiv (U i) X).functor
  let p := fun i => schemeStackMap (Limits.Sigma.ι U i)
  let R := fun i => (X.toSchPseudofunctor.map (Limits.Sigma.ι U i).op.toLoc).toFunctor
  choose e h using fun i => bigJFixed_cell_eval X (Limits.Sigma.ι U i)
  have hb := bigJFixed_coproduct_hom X U (E.obj x) (E.obj y)
  constructor
  · intro f g hfg
    apply E.map_injective
    apply hb.1
    funext i
    apply (cancel_epi (e i x).hom).mp
    exact (h i x y f).symm.trans ((congrArg (fun m => (D i).map (X := p i ≫ x) (Y := p i ≫ y) m ≫ (e i y).hom)
      (congrFun hfg i)).trans (h i x y g))
  · intro a
    obtain ⟨m, hm⟩ := hb.2 (fun i => (e i x).inv ≫ (D i).map (a i) ≫ (e i y).hom)
    refine ⟨E.preimage m, ?_⟩
    funext i
    apply (D i).map_injective
    apply (cancel_mono (e i y).hom).mp
    change (D i).map (X := p i ≫ x) (Y := p i ≫ y) (Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (p i) (E.preimage m)) ≫ _ = _
    rw [h, E.map_preimage, show (R i).map m = _ from congrFun hm i, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack

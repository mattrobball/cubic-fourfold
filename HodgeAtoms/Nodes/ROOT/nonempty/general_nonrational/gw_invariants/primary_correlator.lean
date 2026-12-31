module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Int.Range
import Mathlib.Data.Nat.Upto
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Nilpotent
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped DirectSum TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Each evaluation morphism `ev_i` on a `T`-family of stable maps into `Y` is a morphism
`T → Y` over `Spec ℂ`. -/
theorem eval_comp_structureMap (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (CommRingCat.of ℂ)))
    (x : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩)
    (i : Fin n) :
    (ULift.down (ULiftHom.objDown.{1, 1} (((evaluationMorphisms Y n β i).app ⟨op T⟩).toFunctor.obj x))).as ≫
      Y.structureMap = T.hom := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let t := ((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj x
  change yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
      (t.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom) ≫ Y.structureMap = T.hom
  rw [Category.assoc, pullback.condition]
  have hmap : t.fst.obj.of.obj.map ≫ pullback.snd Y.structureMap T.hom =
      t.fst.obj.of.obj.curve.toBase := t.fst.obj.of.obj.w
  rw [← Category.assoc t.fst.obj.of.obj.map, hmap]
  have hsec : yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
      t.fst.obj.of.obj.curve.toBase = 𝟙 T.left := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, Category.assoc]
    have hiso : t.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map t.fst.obj.of.obj.curve.toBase =
        (MarkedCurveSections.familyOf (n := n) (T := T.left) t.snd.obj).space.hom.hom :=
      congrArg (fun u => u.hom) t.iso.inv.hom.iso.hom.1.w
    have hval : t.snd.val.section_.hom ≫
        (MarkedCurveSections.familyOf (n := n) (T := T.left) t.snd.obj).space.hom.hom =
        𝟙 (CategoryTheory.yoneda.obj T.left) :=
      congrArg (fun u => u.hom) t.snd.val.id
    rw [hiso, hval]
    exact (yoneda.map_id T.left).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) hsec).trans (Category.id_comp T.hom))



end HodgeAtoms

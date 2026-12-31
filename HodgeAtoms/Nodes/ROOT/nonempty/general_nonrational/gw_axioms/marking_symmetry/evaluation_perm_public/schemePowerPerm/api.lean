module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Int.Range
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

universe u w w' v₁ u₁

namespace HodgeAtoms


/-- The `i`-th projection after `schemePowerPerm σ` is the `σ i`-th projection. -/
theorem schemePowerPerm_proj {B : Scheme.{u}} (Y : Over B) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    schemePowerPerm Y n σ ≫
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.hom) i) : schemePower Y n ⟶ Y) =
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) (σ i))
        (WidePullback.π_arrow (fun _ : Fin n => Y.hom) (σ i)) := by
  apply Over.OverMorphism.ext
  exact WidePullback.lift_π (fun _ : Fin n => Y.hom) _ _ _ i

end HodgeAtoms

namespace HodgeAtoms.Stack



/-- The joint evaluation of a relabelled family is the joint evaluation of the family followed by
the coordinate permutation of `Yⁿ`. -/
theorem schemePowerLift_relabel
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (hReindexClosed : ∀ (S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
        (η : (markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (degreeStableMapProperty Y n β).prop S η →
          (degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
      (rSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : ∀ S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
        (rSlice.app S).toFunctor =
          markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
            σ hReindexClosed S)
      (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      schemePowerLift Y.over n
          (fun i => degreeEvaluationOver Y n β S i ((rSlice.app ⟨op S⟩).toFunctor.obj η)) =
        schemePowerLift Y.over n (fun i => degreeEvaluationOver Y n β S i η) ≫
          schemePowerPerm Y.over n σ := by
  intro hReindexClosed rSlice hApp S η
  let _ := degreeStableMapProperty_isClosed Y n β
  symm
  dsimp only [schemePowerPerm]
  rw [schemePowerLift_comp]
  congr 1
  funext i
  rw [degreeEvaluationOver_relabel Y n β σ hReindexClosed rSlice hApp S η i]
  apply Over.OverMorphism.ext
  exact WidePullback.lift_π (fun _ : Fin n => Y.over.hom) _ _ _ (σ i)


end HodgeAtoms.Stack

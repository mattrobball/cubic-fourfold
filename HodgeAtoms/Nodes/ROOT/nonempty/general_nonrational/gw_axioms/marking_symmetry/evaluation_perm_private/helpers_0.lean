module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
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
public import Mathlib.CategoryTheory.Bicategory.End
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

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

universe u w w' v₁ u₁

namespace HodgeAtoms



end HodgeAtoms

namespace HodgeAtoms.Stack

/-- Evaluating the relabelled family at `i` is evaluating the original family at `σ i`. -/
theorem degreeEvaluationOver_relabel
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
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩) (i : Fin n),
      degreeEvaluationOver Y n β S i ((rSlice.app ⟨op S⟩).toFunctor.obj η) =
        degreeEvaluationOver Y n β S (σ i) η := by
  intro hReindexClosed rSlice hApp S η i
  let _ := degreeStableMapProperty_isClosed Y n β
  have hobj : (rSlice.app ⟨op S⟩).toFunctor.obj η =
      (markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
        σ hReindexClosed ⟨op S⟩).obj η := by
    rw [hApp]
  rw [hobj]
  apply Over.OverMorphism.ext
  let F := η.obj.of.obj
  let η' := (markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
    σ hReindexClosed ⟨op S⟩).obj η
  let t₁ := ((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj η'
  let t₂ := ((universalSections Y n β (σ i)).app ⟨op S⟩).toFunctor.obj η
  change yoneda.preimage (t₁.snd.val.section_.hom ≫ t₁.iso.inv.hom.iso.hom.1.left.hom) ≫
      t₁.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom =
    yoneda.preimage (t₂.snd.val.section_.hom ≫ t₂.iso.inv.hom.iso.hom.1.left.hom) ≫
      t₂.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
  have h₁ : yoneda.preimage (t₁.snd.val.section_.hom ≫ t₁.iso.inv.hom.iso.hom.1.left.hom) ≫
      t₁.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom =
      (F.reindex σ.toEmbedding).curve.marking i ≫
        (F.reindex σ.toEmbedding).map ≫ pullback.fst Y.structureMap S.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst Y.structureMap S.hom)
        (universalSections_eval_section Y n β i S η')).trans (Category.assoc _ _ _))
  have h₂ : yoneda.preimage (t₂.snd.val.section_.hom ≫ t₂.iso.inv.hom.iso.hom.1.left.hom) ≫
      t₂.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom =
      F.curve.marking (σ i) ≫ F.map ≫ pullback.fst Y.structureMap S.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst Y.structureMap S.hom)
        (universalSections_eval_section Y n β (σ i) S η)).trans (Category.assoc _ _ _))
  exact h₁.trans h₂.symm




end HodgeAtoms.Stack

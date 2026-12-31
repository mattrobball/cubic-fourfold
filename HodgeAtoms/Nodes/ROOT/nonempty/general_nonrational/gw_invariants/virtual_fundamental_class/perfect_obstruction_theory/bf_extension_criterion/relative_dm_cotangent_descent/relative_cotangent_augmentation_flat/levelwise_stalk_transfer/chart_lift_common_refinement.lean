module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_pair_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Two morphisms from an element `d` into chart-lifts have a common successor: a
chart-lift `Y` with morphisms from each of the two chart-lifts to `Y` and a morphism
from `d` into `Y` that both given morphisms compose to. (A common predecessor, with
morphisms `Y ⟶ Y₁` and `Y ⟶ Y₂`, is not asserted: pointed étale refinement supplies
successors over `d`, e.g. by pulling the total-site objects back over `d` and the
étale charts back over `X`, and finality needs only the resulting zigzag.) -/
@[blueprint "relative_cotangent_stalk_chart_lift_common_refinement"]
theorem chartLiftCommonRefinement (hX : IsDeligneMumford X)
    (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∀ (d : (p.fiber.Elements)ᵒᵖ) (Y₁ Y₂ : ChartLift hS f hf a p)
      (a₁ : d ⟶ (chartLiftFunctor hS f hf a p).obj Y₁)
      (a₂ : d ⟶ (chartLiftFunctor hS f hf a p).obj Y₂),
      ∃ (Y : ChartLift hS f hf a p) (q₁ : Y₁ ⟶ Y) (q₂ : Y₂ ⟶ Y)
        (w : d ⟶ (chartLiftFunctor hS f hf a p).obj Y),
        a₁ ≫ (chartLiftFunctor hS f hf a p).map q₁ = w ∧
          a₂ ≫ (chartLiftFunctor hS f hf a p).map q₂ = w := by
  intro d Y₁ Y₂ a₁ a₂
  obtain ⟨k, ⟨r₁⟩, ⟨r₂⟩⟩ := chartLiftPairCommonRefinement hS f hf a p Y₁ Y₂
  let F : ChartLift hS f hf a p ⥤ (p.fiber.Elements)ᵒᵖ := chartLiftFunctor hS f hf a p
  let b₁ : d ⟶ F.obj k := a₁ ≫ F.map r₁
  let b₂ : d ⟶ F.obj k := a₂ ≫ F.map r₂
  let d' := IsFiltered.coeq b₁ b₂
  let b : F.obj k ⟶ d' := IsFiltered.coeqHom b₁ b₂
  have hb : b₁ ≫ b = b₂ ≫ b := IsFiltered.coeq_condition b₁ b₂
  have hreal : ∃ (k' : ChartLift hS f hf a p) (t : k ⟶ k')
      (h : F.obj k' = d'), F.map t ≫ eqToHom h = b :=
    chartLiftFunctor_exists_map_eq hS f hf a k d' b
  obtain ⟨k', t, hobj, htmap⟩ := hreal
  refine ⟨k', r₁ ≫ t, r₂ ≫ t, b₁ ≫ F.map t, ?_, ?_⟩
  · rw [Functor.map_comp, ← Category.assoc]
  · have hboth : (b₂ ≫ F.map t) ≫ eqToHom hobj = (b₁ ≫ F.map t) ≫ eqToHom hobj := by
      calc (b₂ ≫ F.map t) ≫ eqToHom hobj = b₂ ≫ (F.map t ≫ eqToHom hobj) :=
            Category.assoc _ _ _
        _ = b₂ ≫ b := congrArg (b₂ ≫ ·) htmap
        _ = b₁ ≫ b := hb.symm
        _ = b₁ ≫ (F.map t ≫ eqToHom hobj) := congrArg (b₁ ≫ ·) htmap.symm
        _ = (b₁ ≫ F.map t) ≫ eqToHom hobj := (Category.assoc _ _ _).symm
    have key : b₂ ≫ F.map t = b₁ ≫ F.map t :=
      (cancel_mono (eqToHom hobj)).mp hboth
    rw [Functor.map_comp, ← Category.assoc]
    exact key

end HodgeAtoms.Stack

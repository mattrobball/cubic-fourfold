module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- Complex points of a pullback square over `Spec ℂ` are homeomorphic to the product
of the complex points of the two factors, through the two projections. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.product_points"]
theorem exceptionalAnalyticCharts_productPoints
    {Q A B : Scheme.{0}} {fQ : Q ⟶ Spec (CommRingCat.of ℂ)}
    {fA : A ⟶ Spec (CommRingCat.of ℂ)} {fB : B ⟶ Spec (CommRingCat.of ℂ)}
    {p₁ : Q ⟶ A} {p₂ : Q ⟶ B} (h : IsPullback p₁ p₂ fA fB) (hp : p₁ ≫ fA = fQ) :
    ∃ e : ComplexPoint (Over.mk fQ) ≃ₜ
        ComplexPoint (Over.mk fA) × ComplexPoint (Over.mk fB),
      (∀ z, (e z).1 = Point.map (Over.homMk p₁ hp) z) ∧
      (∀ z, (e z).2 = Point.map (Over.homMk p₂ (h.w.symm.trans hp)) z) := by
  let pointsHomeo {X Y : Over (Spec (CommRingCat.of ℂ))} (e : X ≅ Y) :
      ComplexPoint X ≃ₜ ComplexPoint Y :=
    { toFun := Point.map e.hom
      invFun := Point.map e.inv
      left_inv := fun z => by
        rw [← Point.map_comp_apply, e.hom_inv_id, Point.map_id]
      right_inv := fun z => by
        rw [← Point.map_comp_apply, e.inv_hom_id, Point.map_id]
      continuous_toFun := Point.continuous_map e.hom
      continuous_invFun := Point.continuous_map e.inv }
  let eQ : Over.mk fQ ≅ Over.mk fA ⊗ Over.mk fB :=
    Over.isoMk h.isoPullback (by
      show h.isoPullback.hom ≫ (pullback.fst fA fB ≫ fA) = fQ
      rw [← Category.assoc, h.isoPullback_hom_fst, hp])
  have hfst : eQ.hom ≫ CartesianMonoidalCategory.fst (Over.mk fA) (Over.mk fB) =
      (Over.homMk p₁ hp : Over.mk fQ ⟶ Over.mk fA) := by
    apply Over.OverMorphism.ext
    simp [eQ, h.isoPullback_hom_fst]
  have hsnd : eQ.hom ≫ CartesianMonoidalCategory.snd (Over.mk fA) (Over.mk fB) =
      (Over.homMk p₂ (h.w.symm.trans hp) : Over.mk fQ ⟶ Over.mk fB) := by
    apply Over.OverMorphism.ext
    simp [eQ, h.isoPullback_hom_snd]
  refine ⟨(pointsHomeo eQ).trans
    (analyticProductCompatibility (Over.mk fA) (Over.mk fB)), fun z => ?_, fun z => ?_⟩
  · have hz : ((pointsHomeo eQ).trans
        (analyticProductCompatibility (Over.mk fA) (Over.mk fB)) z).1 =
        Point.map (CartesianMonoidalCategory.fst (Over.mk fA) (Over.mk fB)) (Point.map eQ.hom z) := by
      show (analyticProductCompatibility (Over.mk fA) (Over.mk fB)
        (Point.map eQ.hom z)).1 = _
      exact congrArg Prod.fst (analyticProductCompatibility_apply (Over.mk fA) (Over.mk fB)
        (Point.map eQ.hom z))
    rw [hz, ← Point.map_comp_apply, hfst]
  · have hz : ((pointsHomeo eQ).trans
        (analyticProductCompatibility (Over.mk fA) (Over.mk fB)) z).2 =
        Point.map (CartesianMonoidalCategory.snd (Over.mk fA) (Over.mk fB)) (Point.map eQ.hom z) := by
      show (analyticProductCompatibility (Over.mk fA) (Over.mk fB)
        (Point.map eQ.hom z)).2 = _
      exact congrArg Prod.snd (analyticProductCompatibility_apply (Over.mk fA) (Over.mk fB)
        (Point.map eQ.hom z))
    rw [hz, ← Point.map_comp_apply, hsnd]

end HodgeAtoms

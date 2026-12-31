module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

theorem geometricBorelEvaluationProjections_diagonal
    (n : ℕ) {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY) :
    let Δ := (Over.map B.hom).map (Pi.lift (fun _ : Fin n => 𝟙 Y))
    let p := geometricBorelEvaluationProjections s n B Y eB eY
    complexAnalytification.map Δ ≫ p.1 = TopCat.ofHom eY.toContinuousMap ≫
      borelApproximationMap (ContinuousMap.const (ComplexPoint X) PUnit.unit)
        (fun _ _ => rfl) s ∧
    ∀ j, complexAnalytification.map Δ ≫ p.2 j = TopCat.ofHom eY.toContinuousMap := by
  intro Δ p
  constructor
  · ext x
    have hw : Δ ≫ (Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl :
        (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)) ⟶ B) =
        (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) := by
      apply Over.OverMorphism.ext
      exact Over.w (Pi.lift (fun _ : Fin n => 𝟙 Y))
    have he (z : borelApproximation (ComplexPoint X) s) :
        borelApproximationPointProjection (ComplexPoint X) s z =
          borelApproximationMap (ContinuousMap.const (ComplexPoint X) PUnit.unit)
            (fun _ _ => rfl) s z := by
      refine TauCeti.BalancedProduct.ind ?_ z
      intro v y
      exact (borelApproximationPointProjection_mk s v y).trans
        (borelApproximationMap_mk (ContinuousMap.const (ComplexPoint X) PUnit.unit)
          (fun _ _ => rfl) s v y).symm
    exact (congrArg eB ((Point.map_comp_apply _ _ x).symm.trans
      (congrArg (fun f => Point.map f x) hw))).trans ((h.base_comp x).trans (he (eY x)))
  · intro j
    ext x
    have hj : Δ ≫ (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) j) =
        𝟙 ((Over.map B.hom).obj Y) := by
      unfold Δ
      rw [← Functor.map_comp, Pi.lift_comp_π]
      exact (Over.map B.hom).map_id Y
    exact congrArg eY ((Point.map_comp_apply _ _ x).symm.trans
      ((congrArg (fun f => Point.map f x) hj).trans (Point.map_id x)))

end HodgeAtoms

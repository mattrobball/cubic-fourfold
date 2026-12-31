module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import all HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonoidalCategory

attribute [local instance high] SubMulAction.mulAction

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Hβ(" K ":" X ")" =>
  (fun j => (borelCohomology (ModuleCat.of K K) X j : Type))

universe u

/-- Forget the fibre coordinate of a finite Borel model: `[v, x] ↦ [v, *]`. -/
def borelApproximationPointProjection (X : Type u) [TopologicalSpace X] [MulAction ℂˣ X]
    (s : ℕ) : borelApproximation X s → borelApproximation PUnit.{u + 1} s :=
  fun z => TauCeti.BalancedProduct.mapRight (fun _ : X => (PUnit.unit : PUnit.{u + 1}))
    (fun _ _ => rfl) z

/-- On a representative of a balanced product, forgetting the fibre coordinate keeps the
vector. -/
theorem borelApproximationPointProjection_mk {F : Type u} [TopologicalSpace F] [MulAction ℂˣ F]
    (s : ℕ) (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : F) :
    borelApproximationPointProjection F s (TauCeti.BalancedProduct.mk ℂˣ w x) =
      TauCeti.BalancedProduct.mk ℂˣ w (PUnit.unit : PUnit.{u + 1}) :=
  TauCeti.BalancedProduct.mapRight_mk _ _ w x

/-- The projective projection of a finite Borel model does not depend on the fibre
coordinate: points `[w, x]` and `[w, x']` with the same vector `w` have the same image. -/
theorem finiteModelProjectiveProjection_mk_eq {F : Type u} [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] {F' : Type u} [TopologicalSpace F'] [MulAction ℂˣ F']
    [ContinuousSMul ℂˣ F'] (s : ℕ) (w : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : F)
    (x' : F') :
    finiteModelProjectiveProjection F s (TauCeti.BalancedProduct.mk ℂˣ w x) =
      finiteModelProjectiveProjection F' s (TauCeti.BalancedProduct.mk ℂˣ w x') := by
  have h1 : finiteModelProjectiveProjection F s (TauCeti.BalancedProduct.mk ℂˣ w x) =
      TauCeti.ComplexProjectiveSpace.mk s
        (TauCeti.normalizeToSphere
          (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × F => WithLp.toLp 2 p.1.val)
          ((PiLp.continuous_toLp 2 (fun _ : Fin (s + 1) => ℂ)).comp
            (continuous_subtypeVal.comp continuous_fst))
          (fun p h => p.1.property (congrArg WithLp.ofLp h)) (w, x)) := rfl
  have h2 : finiteModelProjectiveProjection F' s (TauCeti.BalancedProduct.mk ℂˣ w x') =
      TauCeti.ComplexProjectiveSpace.mk s
        (TauCeti.normalizeToSphere
          (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × F' => WithLp.toLp 2 p.1.val)
          ((PiLp.continuous_toLp 2 (fun _ : Fin (s + 1) => ℂ)).comp
            (continuous_subtypeVal.comp continuous_fst))
          (fun p h => p.1.property (congrArg WithLp.ofLp h)) (w, x')) := rfl
  rw [h1, h2]
  congr 1
  apply Subtype.ext
  rw [TauCeti.coe_normalizeToSphere_apply, TauCeti.coe_normalizeToSphere_apply]

/-- The projective projection of a finite Borel model factors through the forgetful map of
the fibre coordinate. -/
theorem finiteModelProjectiveProjection_forget {F : Type u} [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (s : ℕ) (z : borelApproximation F s) :
    finiteModelProjectiveProjection F s z =
      finiteModelProjectiveProjection PUnit s (borelApproximationPointProjection F s z) := by
  induction z using TauCeti.BalancedProduct.ind with
  | h w x =>
    rw [borelApproximationPointProjection_mk]
    exact finiteModelProjectiveProjection_mk_eq s w x (PUnit.unit : PUnit.{u + 1})

namespace BorelAssociatedBundleChart

theorem cover_surjective {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY) :
    ∀ y : ComplexPoint ((Over.map B.hom).obj Y), ∃ (u : ComplexPoint U) (x : ComplexPoint X),
      Point.map cover (CartesianMonoidalCategory.lift u x) = y := by
  intro y
  have hrep : ∃ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : ComplexPoint X),
      eY y = TauCeti.BalancedProduct.mk ℂˣ v x :=
    TauCeti.BalancedProduct.ind (fun v x => ⟨v, x, rfl⟩) (eY y)
  obtain ⟨v, x, hvx⟩ := hrep
  refine ⟨coordinates.symm v, x, ?_⟩
  apply eY.injective
  rw [hvx]
  have hchart := (h.2 (coordinates.symm v)).2 x
  rw [Homeomorph.apply_symm_apply] at hchart
  exact hchart

theorem base_comp {s : ℕ} {U X B : Over S} [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (y : ComplexPoint ((Over.map B.hom).obj Y)) :
    eB (Point.map (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) y) =
      borelApproximationPointProjection (ComplexPoint X) s (eY y) := by
  have hrep : ∃ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x : ComplexPoint X),
      eY y = TauCeti.BalancedProduct.mk ℂˣ v x :=
    TauCeti.BalancedProduct.ind (fun v x => ⟨v, x, rfl⟩) (eY y)
  obtain ⟨v, x, hvx⟩ := hrep
  set u := coordinates.symm v
  have hy : Point.map cover (CartesianMonoidalCategory.lift u x) = y := by
    apply eY.injective
    rw [hvx]
    have hchart := (h.2 u).2 x
    rw [show coordinates u = v from coordinates.apply_symm_apply v] at hchart
    exact hchart
  rw [← hy]
  have hL : Point.map (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)
      (Point.map cover (CartesianMonoidalCategory.lift u x)) = Point.map π u := by
    rw [← Point.map_comp_apply cover (Over.homMk Y.hom rfl) (CartesianMonoidalCategory.lift u x),
      h.1, Point.map_comp_apply]
    congr 1
    exact CartesianMonoidalCategory.lift_fst u x
  rw [hL, (h.2 u).2 x, borelApproximationPointProjection_mk, (h.2 u).1]

end BorelAssociatedBundleChart

/-- For a product of copies of an associated bundle, the structure map of the product is
the structural map of any factor composed with the corresponding product projection. -/
theorem over_map_prod_π_comp {B : Over S} {Y : Over B.left} (n : ℕ) (i : Fin n) :
    (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i) ≫
        (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) =
      (Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl :
        (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)) ⟶ B) := by
  apply CategoryTheory.Over.OverMorphism.ext
  simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.map_map_left,
    CategoryTheory.Over.homMk_left]
  exact (Pi.π (fun _ : Fin n => Y) i).w

/-- The composite of a marked projection of the evaluation product with the projective
projection equals the base projection followed by the projective projection. -/
theorem geometricBorelEvaluationProjections_comp_proj {s n : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)] {Y : Over B.left}
    {π : U ⟶ B}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY) (i : Fin n) :
    (geometricBorelEvaluationProjections s n B Y eB eY).2 i ≫
        TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint X) s) =
      (geometricBorelEvaluationProjections s n B Y eB eY).1 ≫
        TopCat.ofHom (finiteModelProjectiveProjection PUnit s) := by
  ext x
  show finiteModelProjectiveProjection (ComplexPoint X) s
      (eY (Point.map ((Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)) x)) =
    finiteModelProjectiveProjection PUnit s
      (eB (Point.map (Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl) x))
  rw [finiteModelProjectiveProjection_forget s]
  rw [← BorelAssociatedBundleChart.base_comp h
    (Point.map ((Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)) x)]
  congr 1
  have hpt : Point.map (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)
      (Point.map ((Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)) x) =
      Point.map (Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl :
        (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)) ⟶ B) x := by
    rw [← Point.map_comp_apply]
    exact congrArg (fun f => Point.map f x) (over_map_prod_π_comp (B := B) (Y := Y) n i)
  rw [hpt]

/-- On a geometrically marked finite Borel stage, the composite of every marked
projection with the projective projection equals the base projection followed by the
projective projection. -/
theorem geometricBorelStage_pr_comp_proj
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage) (i : Fin n) :
    stage.pr i ≫ TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Y.over) s) =
      stage.p ≫ TopCat.ofHom (finiteModelProjectiveProjection PUnit s) := by
  classical
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, _, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, -, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  rw [hstage_eq]
  exact geometricBorelEvaluationProjections_comp_proj (n := n) hchart i

/-- On a geometrically marked finite Borel stage, the degree-two weight-one Chern class pulled
back along a marked projection from the projective projection equals the same class pulled back
along the base projection. -/
theorem geometricBorelStage_pr_stageLambda_eq
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage) (i : Fin n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (stage.pr i) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Y.over) s)) 2).hom
          (weightOneChernClass s)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (stage.p) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection PUnit s)) 2).hom
          (weightOneChernClass s)) := by
  rw [← TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ),
    ← TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)]
  exact congrArg (fun m => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) m 2).hom (weightOneChernClass s))
    (geometricBorelStage_pr_comp_proj h i)

/-- P3: on a geometrically marked finite Borel stage, the degree-two equivariant parameter
pulled back along every marked projection equals the equivariant parameter pulled back from
the base. -/
theorem geometricBorelStage_pr_lambda_eq
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    (hs : 2 ≤ s)
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage) (i : Fin n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (stage.pr i) 2).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 s hs).symm
          (DirectSum.component ℂ ℕ (fun k => Hβ(ℂ : ComplexPoint Y.over) k) 2
            (borelLambda (ComplexPoint Y.over) ℂ))) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (stage.p) 2).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit 2 s hs).symm
          (DirectSum.component ℂ ℕ (fun k => Hβ(ℂ : PUnit) k) 2
            (borelLambda PUnit ℂ))) := by
  classical
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, _, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, -, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  rw [hstage_eq]
  change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      ((geometricBorelEvaluationProjections s n _ Yb eB eY).2 i) 2).hom
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2 s hs).symm
        (DirectSum.component ℂ ℕ (fun k => Hβ(ℂ : ComplexPoint Y.over) k) 2
          (borelLambda (ComplexPoint Y.over) ℂ))) =
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      ((geometricBorelEvaluationProjections s n _ Yb eB eY).1) 2).hom
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit 2 s hs).symm
        (DirectSum.component ℂ ℕ (fun k => Hβ(ℂ : PUnit) k) 2
          (borelLambda PUnit ℂ)))
  rw [stabilitySymm_borelLambda_two (Z := ComplexPoint Y.over) hs,
    stabilitySymm_borelLambda_two (Z := PUnit) hs]
  rw [← TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ),
    ← TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)]
  exact congrArg (fun m => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) m 2).hom (weightOneChernClass s))
    (geometricBorelEvaluationProjections_comp_proj (n := n) hchart i)

end HodgeAtoms

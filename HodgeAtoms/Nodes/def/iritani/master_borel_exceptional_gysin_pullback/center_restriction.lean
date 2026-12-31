module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection
import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback.section_restriction
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_hyperplane_fixed_center_weight
import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- The inverse of the stable restriction map is the inverse of the stability equivalence. -/
private theorem borelStability_ofBijective_symm (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k n : ℕ) (hkn : k ≤ n)
    (hb : Function.Bijective
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
        (finiteModelInclusion Y k n hkn).op).hom))
    (y : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    (LinearEquiv.ofBijective
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
          (finiteModelInclusion Y k n hkn).op).hom) hb).symm y =
      (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k n hkn).symm y := by
  refine (LinearEquiv.ofBijective
    (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
      (finiteModelInclusion Y k n hkn).op).hom) hb).injective ?_
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  exact ((borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y k n hkn _).symm.trans
    (LinearEquiv.apply_symm_apply _ _)).symm

/-- The exceptional Gysin pullback restricts to the centre component as multiplication by the
equivariant parameter. -/
@[blueprint "master_borel_exceptional_gysin_center_restriction"]
theorem masterBorelExceptionalGysinPullback_center_restriction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    ∀ b : BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ, 
      (ρ (exc b)).2.1 = borelLambda _ ℂ * b := by
  intro exc ρ b
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X.over, I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X.over, I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X.over, I]
  obtain ⟨σ, π, -, hπleft, hσπ, hσj, hσT, hπT, -⟩ :=
    exceptionalCenterSectionFactorization X.over ⟨inferInstance, inferInstance⟩ I r hr
      hcodim g h
  have hcen : ∀ (t : ℂˣ) (x : ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))),
      Point.continuousMap g.centerComponent (t • x) =
        t • Point.continuousMap g.centerComponent x :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have hρ : ∀ v, (ρ v).2.1 =
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hcen v :=
    fun v => congrArg (fun y => y.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g v)
  rw [hρ]
  haveI hcont : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  have hweight : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σ) hσT 2).hom h.pHat =
      -(borelLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ 2) := by
    apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ)
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) 2 2 le_rfl).symm.injective
    refine (exceptionalHyperplaneFixedCenterWeight g h σ hσj hσT 2 le_rfl).trans ?_
    refine Eq.trans ?_ (map_neg _ _).symm
    exact congrArg (fun y => -y) (stabilitySymm_borelLambda_two
      (Z := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (n := 2) le_rfl).symm
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | of k β =>
    let stage := degenerationBorelStageGeometryData X.over ⟨inferInstance, inferInstance⟩ I r hr
      hcodim g h
    let data := stage.2.2.2 (k + 2)
    let hgeo := data.2.2.2.2.2.2
    letI := data.1
    letI := data.2.1
    letI := data.2.2.1
    letI := data.2.2.2.1
    letI := data.2.2.2.2.1
    letI := data.2.2.2.2.2.1
    letI := hgeo.1
    letI := hgeo.2.1
    letI := complexChartRealCharts (stage.1 + (k + 2))
      (borelApproximation (ComplexPoint D̂[X.over, I]) (k + 2))
    letI := complexChartRealCharts (stage.1 + (k + 2) + 1)
      (borelApproximation (ComplexPoint W[X.over, I]) (k + 2))
    have hexc := masterBorelExceptionalGysinPullback_lof X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h π hπleft hπT k β
    refine (congrArg (borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap g.centerComponent) hcen) hexc).trans ?_
    refine borelCohomologyRingPullback_section_eq_lambda_mul
      (Point.continuousMap (masterBlowupExceptionalι X.over I)) h.analyticInclusion_equivariant
      (Point.continuousMap σ) hσT (Point.continuousMap π) hπT
      (Point.continuousMap g.centerComponent) hcen ?_ ?_ h.pHat hweight k β _ ?_
    · intro z
      change (z ≫ σ) ≫ π = z
      rw [Category.assoc, hσπ, Category.comp_id]
    · intro z
      change z ≫ g.centerComponent = (z ≫ σ) ≫ masterBlowupExceptionalι X.over I
      rw [Category.assoc, hσj]
    · have he := exceptionalStage_normalClass_eq_neg_pHatStage X.over ⟨inferInstance, inferInstance⟩
        I g h stage.1 stage.2.1 stage.2.2.1 (k + 2) (by omega) data.1 data.2.1 data.2.2.1
        data.2.2.2.1 data.2.2.2.2.1 data.2.2.2.2.2.1 hgeo
      have hself := equivariantGysin_selfIntersection_stage k (stage.1 + (k + 2)) (by omega)
        (complexChartTauOrientationData (stage.1 + (k + 2))
          (borelApproximation (ComplexPoint D̂[X.over, I]) (k + 2)))
        (complexChartTauOrientationData (stage.1 + (k + 2) + 1)
          (borelApproximation (ComplexPoint W[X.over, I]) (k + 2)))
        (Point.continuousMap (masterBlowupExceptionalι X.over I))
        h.analyticInclusion_equivariant hgeo.2.2.1
        (finiteBorelCohomologyStability (ComplexPoint D̂[X.over, I]) k (k + 2) k
          (by omega) (by omega))
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap π) hπT k).hom β)
      rw [borelRestriction_eq_singularCohomologyMap]
      refine hself.trans ?_
      exact congrArg₂ (fun a b => (borelApproximation (ComplexPoint D̂[X.over, I]) (k + 2)).singularCup ℂ
        (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom k 2 (k + 2) rfl a b)
        (borelStability_ofBijective_symm (ComplexPoint D̂[X.over, I]) k (k + 2)
          (Nat.le_add_right k 2) _ _) he

end HodgeAtoms

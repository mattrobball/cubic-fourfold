module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.paired_lines_first_chern_neg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.finite_borel_lambda_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_sigma_hyperplane_dual_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.trivial_weight_one_equivariant_chern_lambda

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "coreP[" X "," I "," g "]" => topologicalLineBundleOnPoints (Over.mk (D̂[X,I]).hom)
  ((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj (g).deformationCartier.toInvertibleSheaf).obj
  (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)

/-- On the fixed section of the exceptional projective bundle, its hyperplane line is
the dual of the weight-one trivial summand. -/
@[blueprint "exceptional_hyperplane_fixed_center_weight"]
theorem exceptionalHyperplaneFixedCenterWeight
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    ∀ (hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap σ (t • z) = t • Point.continuousMap σ z) (k : ℕ) (hk : 2 ≤ k),
      (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) 2 k hk).symm
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σ) hσT 2).hom h.pHat) =
        -(pull (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Z[X,I]) k)) 2
          (weightOneChernClass k)) := by
  intro hσT k hk
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  have hstage2 : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap σ) hσT 2).hom
        h.pHat =
      -((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Z[X,I]) 2)) 2).hom
        (weightOneChernClass 2)) := by
    rw [h.pHat_firstChern]
    obtain ⟨hP₁, hPₘ, hPcont, hEq⟩ :=
      (equivariantFirstChernClass_pullback_dual (Point.continuousMap σ) hσT).1 _
        h.analyticHyperplane.lift h.analyticHyperplane.lift_one
        h.analyticHyperplane.lift_mul h.analyticHyperplane.lift_continuous
    refine hEq.trans ?_
    obtain ⟨hB1, hBmul, hBcont, hB⟩ :=
      trivialWeightOneEquivariantChernLambda (Y := ComplexPoint Z[X,I]) (fun t z => rfl)
    obtain ⟨pair, hpair_cont, hpair_inv, hpair_perf⟩ :=
      exceptionalSigmaHyperplaneDualPairing g h σ hσ hσT
    refine Eq.trans (@equivariantFirstChernClass_neg_of_perfectPairing
      (ComplexPoint Z[X,I]) _ _ _ (fun _ : ComplexPoint Z[X,I] => ℂ)
      ((⇑(Point.continuousMap σ)) *ᵖ (coreP[X,I,g]).Fiber)
      _ _ _ _ _ _
      (fun y => (coreP[X,I,g]).addCommGroupFiber (Point.continuousMap σ y))
      (fun y => (coreP[X,I,g]).moduleFiber (Point.continuousMap σ y))
      (fun y => inferInstanceAs (TopologicalSpace
        (((⇑(Point.continuousMap σ)) *ᵖ (coreP[X,I,g]).Fiber) y)))
      (Pullback.TotalSpace.topologicalSpace ℂ (coreP[X,I,g]).Fiber (Point.continuousMap σ))
      (FiberBundle.pullback (Point.continuousMap σ))
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := (coreP[X,I,g]).Fiber)
        (Point.continuousMap σ))
      (fun t _ => (t : ℂ) • ContinuousLinearMap.id ℂ ℂ) hB1 hBmul hBcont
      (fun t y => id (cast (congrArg (fun u => (coreP[X,I,g]).Fiber (Point.continuousMap σ y) →L[ℂ]
          (coreP[X,I,g]).Fiber u) (hσT t y).symm)
        (h.analyticHyperplane.lift t (Point.continuousMap σ y))))
      hP₁ hPₘ hPcont pair hpair_cont hpair_inv hpair_perf) ?_
    exact congrArg Neg.neg hB
  rw [hstage2]
  exact (map_neg (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) 2 k hk).symm _).trans
    (congrArg Neg.neg (finiteBorelLambdaStability (Y := ComplexPoint Z[X,I]) k hk))

end HodgeAtoms

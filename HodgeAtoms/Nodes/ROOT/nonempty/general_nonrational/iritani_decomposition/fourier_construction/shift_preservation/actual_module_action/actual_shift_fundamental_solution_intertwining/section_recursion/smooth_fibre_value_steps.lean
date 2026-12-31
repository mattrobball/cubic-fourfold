module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_surjective
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.stage_restriction_pullback
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
/-- The square of the equivariant parameter. -/
local notation "lam2(" W ")" => Polynomial.aeval
  (borelLambda (ComplexPoint (SmoothProjectiveComplexVariety.over W)) ℂ) (Polynomial.X ^ 2 : Polynomial ℂ)
/-- The restriction of an equivariant class to a finite algebraic model. -/
local notation "st(" V "," W "," s "," y ")" => ordinaryCohomologyPullback ℂ
  (Homeomorph.toContinuousMap (StandardBorelStage.points V))
  (borelStageRestriction (ComplexPoint (SmoothProjectiveComplexVariety.over W)) s y)

/-- The dimensions of two smooth projective varieties of relative dimensions `m + 1` and `m`. -/
theorem smoothProjective_dim_step (Q D : SmoothProjectiveComplexVariety) (m : ℕ)
    (hQ : SmoothOfRelativeDimension (m + 1) Q.over.hom)
    (hD : SmoothOfRelativeDimension m D.over.hom) :
    TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1 := by
  rw [SmoothOfRelativeDimension.dim_eq (f := Q.over.hom) (m + 1),
    SmoothOfRelativeDimension.dim_eq (f := D.over.hom) m]

/-- A morphism of smooth projective varieties over the complex numbers is proper. -/
theorem smoothProjective_isProper (A B : SmoothProjectiveComplexVariety) (g : A.over ⟶ B.over) :
    IsProper g.left := by
  have : IsProper (g.left ≫ B.over.hom) := by
    rw [Over.w g]
    infer_instance
  exact IsProper.of_comp g.left B.over.hom

namespace StandardBorelStage

variable {s : ℕ} {b : StandardBorelBase s} {W W' : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    [ModObj (T₁).X W'.over] [MulAction ℂˣ (ComplexPoint W'.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W'.over)]

/-- Restriction to finite models commutes with pullback along a map of finite models. -/
theorem restriction_map (V : StandardBorelStage b W) (V' : StandardBorelStage b W')
    (gc : C(ComplexPoint W.over, ComplexPoint W'.over))
    (hg : ∀ (t : ℂˣ) x, gc (t • x) = t • gc x) (G : V.variety.over ⟶ V'.variety.over)
    (h : ∀ z, V'.points (Point.map G z) = (borelApproximationMap gc hg s).hom (V.points z))
    (y : BorelCohomologyRing (ComplexPoint W'.over) ℂ) :
    st(V, W, s, borelCohomologyRingPullback gc hg y) =
      ordinaryCohomologyPullback ℂ (complexAnalytification.map G).hom st(V', W', s, y) := by
  rw [borelStageRestriction_pullback, ← ordinaryCohomologyPullback_comp]
  have e : (borelApproximationMap gc hg s).hom.comp V.points.toContinuousMap =
      (V'.points.toContinuousMap : C(ComplexPoint V'.variety.over,
        borelApproximation (ComplexPoint W'.over) s)).comp (complexAnalytification.map G).hom :=
    ContinuousMap.ext fun z => (h z).symm
  refine (congrArg (fun m : C(ComplexPoint V.variety.over,
    borelApproximation (ComplexPoint W'.over) s) => ordinaryCohomologyPullback ℂ m
    (borelStageRestriction (ComplexPoint W'.over) s y)) e).trans ?_
  exact ordinaryCohomologyPullback_comp (complexAnalytification.map G).hom (V'.points.toContinuousMap :
    C(ComplexPoint V'.variety.over, borelApproximation (ComplexPoint W'.over) s)) _

/-- Restriction to a finite model is multiplicative. -/
theorem restriction_mul (V : StandardBorelStage b W)
    (y z : BorelCohomologyRing (ComplexPoint W.over) ℂ) :
    st(V, W, s, y * z) = st(V, W, s, y) * st(V, W, s, z) := by
  rw [borelStageRestriction_mul]
  exact map_mul _ _ _

/-- Restriction to a finite model preserves the unit. -/
theorem restriction_one (V : StandardBorelStage b W) : st(V, W, s, 1) = 1 := by
  have h : borelStageRestriction (ComplexPoint W.over) s 1 = 1 :=
    congrFun (borelStageRestriction_cons_unit (ComplexPoint W.over) s
      (Fin.elim0 : Fin 0 → BorelCohomologyRing (ComplexPoint W.over) ℂ)) 0
  rw [h]
  exact map_one _

/-- On finite models, the three-point invariants with the class of a fixed point are the
invariants of the finite model of the point. -/
theorem point_divisor_value (hs : 2 ≤ s) (hW : IsRankOneTorusAction W)
    (hW' : IsRankOneTorusAction W') (V : StandardBorelStage b W) (V' : StandardBorelStage b W')
    (w : ComplexPoint (standardBorelPair s).torsorObject.E)
    [IsClosedImmersion (V.fibre w).left] [IsClosedImmersion (V'.fibre w).left]
    (hval : ∀ q : Polynomial ℂ, IsGeometricBorelDescendantValue W' 3 0
      ![Polynomial.aeval (borelLambda (ComplexPoint W'.over) ℂ) q, 1, 1] (fun _ => 0) q)
    (o : ComplexPoint W.over)
    (ho : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit o (t • x) =
      t • ContinuousMap.const PUnit o x)
    (η : BorelCohomologyRing (ComplexPoint W.over) ℂ)
    (hη : ∀ (y : BorelCohomologyRing (ComplexPoint W.over) ℂ) (q : Polynomial ℂ),
      borelCohomologyRingPullback (ContinuousMap.const PUnit o) ho y =
        Polynomial.aeval (borelLambda PUnit ℂ) q →
      IsGeometricBorelDescendantValue W 3 0 ![η, y, 1] (fun _ => 0) q)
    (hoT : ∀ (t : ℂˣ) z, ContinuousMap.const (ComplexPoint W'.over) o (t • z) =
      t • ContinuousMap.const (ComplexPoint W'.over) o z)
    (G : V'.variety.over ⟶ V.variety.over)
    (h : ∀ z, V.points (Point.map G z) =
      (borelApproximationMap (ContinuousMap.const (ComplexPoint W'.over) o) hoT s).hom (V'.points z))
    (y : OrdinaryCohomologyRing (ComplexPoint V.variety.over) ℂ) :
    complexDescendantCorrelator V.variety 3 (fun _ => 0) 0 ![st(V, W, s, η), y, 1] =
      complexDescendantCorrelator V'.variety 3 (fun _ => 0) 0
        ![ordinaryCohomologyPullback ℂ (complexAnalytification.map G).hom y, 1, 1] := by
  obtain ⟨c, -, corr⟩ := StandardBorelStage.correlator_eq_coeff hs b
  obtain ⟨y, rfl⟩ := StandardBorelStage.restrict_surjective hs W hW V y
  obtain ⟨q, hq⟩ := borelPoint_aeval_surjective
    (borelCohomologyRingPullback (ContinuousMap.const PUnit o) ho y)
  have h1 := corr W hW V w 2 0 ![η, y, 1] q (hη y q hq.symm)
  have h2 := corr W' hW' V' w 2 0 _ q (hval q)
  rw [map_zero] at h1 h2
  have hy : borelCohomologyRingPullback (ContinuousMap.const (ComplexPoint W'.over) o) hoT y =
      Polynomial.aeval (borelLambda (ComplexPoint W'.over) ℂ) q := by
    let u : C(ComplexPoint W'.over, PUnit) := ContinuousMap.const _ PUnit.unit
    have hu : ∀ (t : ℂˣ) z, u (t • z) = t • u z := fun _ _ => rfl
    refine (borelCohomologyRingPullback_comp (ContinuousMap.const PUnit o) ho u hu hoT y).trans ?_
    rw [← hq, ← Polynomial.aeval_algHom_apply, borelCohomologyRingPullback_lambda]
  refine Eq.trans (congrArg _ ?_) (h1.trans (h2.symm.trans (congrArg _ ?_)))
  · funext i
    fin_cases i
    · rfl
    · rfl
    · exact (restriction_one V).symm
  · funext i
    fin_cases i
    · exact (congrArg (fun z => st(V', W', s, z)) hy).symm.trans (restriction_map V' V _ hoT G h y)
    · exact restriction_one V'
    · exact restriction_one V'

end StandardBorelStage

/-- Multiplying the first insertion by the square of the equivariant parameter multiplies the
value by the square of the variable. -/
theorem geometricBorelDescendantValue_cons_lambda_sq (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (n : ℕ) (e : effectiveNumericalCurveClasses W.structureMap)
    (u : BorelCohomologyRing (ComplexPoint W.over) ℂ)
    (v : Fin n → BorelCohomologyRing (ComplexPoint W.over) ℂ) (q : Polynomial ℂ)
    (h : IsGeometricBorelDescendantValue W (n + 1) e (Fin.cons u v) (fun _ => 0) q) :
    IsGeometricBorelDescendantValue W (n + 1) e (Fin.cons (lam2(W) * u) v) (fun _ => 0)
      (Polynomial.X ^ 2 * q) := by
  have h := geometricBorelDescendantValue_smul W (n + 1) e _ _ 0 (Polynomial.X ^ 2) q h
  rw [Fin.update_cons_zero] at h
  exact h

end HodgeAtoms

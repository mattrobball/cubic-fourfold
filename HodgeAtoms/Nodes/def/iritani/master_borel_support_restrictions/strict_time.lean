module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import Hironaka.Scheme.BlowUp.Glue.Global

import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_line_action
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_coordinate
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.chart_character_scaling
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "D0" => (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
  Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- The regular coordinate on the standard zero chart of the complex projective
line evaluates after scaling by a nonzero complex number t to t times its original value. -/
theorem evaluate_plChartS0_scaling (t : ℂˣ) (r : ComplexPoint Pline)
    (hr : r.underlying ∈ D0) :
    Point.evaluate D0 plChartS0 (Point.map
      (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1))
      (lift (ClosedPointAction.pointsEquiv.symm t) r)) =
      (t : ℂ) * Point.evaluate D0 plChartS0 r := by
  let τ : ComplexPoint (Grp.X T) := ClosedPointAction.pointsEquiv.symm t
  let v : ComplexPoint (Grp.X T ⊗ Pline) := lift τ r
  let a := projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)
  let pr := snd (Grp.X T) Pline
  let pt := fst (Grp.X T) Pline
  let O := pr.left ⁻¹ᵁ D0
  have hv1 : Point.map pt v = τ := lift_fst _ _
  have hv2 : Point.map pr v = r := lift_snd _ _
  have hvO : v.underlying ∈ O := by
    change (Point.map pr v).underlying ∈ D0
    rw [hv2]
    exact hr
  obtain ⟨hpre, -, hχ⟩ := projectiveTimeCharacter_explicit
  rw [projectiveLineChartAction_smul] at hpre
  have hval := projectiveLineScalingMorphism_appLE_plChartS0 hpre
  let e := TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1))
  let mon := ((Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : Fin 1) 1)) 1))
  let χ : Γ((Grp.X T).left, ⊤) := e.symm ▸ mon
  have hτ : Point.evaluate ⊤ χ τ = (t : ℂ) := by
    have he : χ = (eqToHom e).appTop mon := (appTop_eqToHom_transport e mon).symm
    rw [he, evaluate_eq_appLE _ _ _ le_top, Stacks.Smooth.appLE_top_top]
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (hχ t)).trans
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id_apply _)
  have hc : Point.evaluate O ((Grp.X T ⊗ Pline).left.presheaf.map O.leTop.op
      (pt.left.appTop.hom χ)) v = (t : ℂ) := by
    refine (Point.evaluate_res (show O ≤ ⊤ from le_top) (pt.left.appTop.hom χ) v hvO).symm.trans ?_
    have htop : Point.evaluate ⊤ (pt.left.appTop χ) v =
        Point.evaluate ⊤ χ (Point.map pt v) := by
      rw [← Stacks.Smooth.appLE_top_top]
      exact complexPoint_evaluate_appLE pt le_top χ v trivial
    rw [htop, hv1, hτ]
  have hmul : ∀ u₁ u₂ : Γ((Grp.X T ⊗ Pline).left, O),
      Point.evaluate O (u₁ * u₂) v = Point.evaluate O u₁ v * Point.evaluate O u₂ v := by
    intro u₁ u₂
    simp only [Point.evaluate, dite_eq_left hvO, map_mul]
  have hr' : Point.evaluate O (pr.left.appLE D0 O le_rfl plChartS0) v =
      Point.evaluate D0 plChartS0 r := by
    have hr₀ : Point.evaluate O (pr.left.appLE D0 O le_rfl plChartS0) v =
        Point.evaluate D0 plChartS0 (Point.map pr v) :=
      complexPoint_evaluate_appLE pr le_rfl plChartS0 v hvO
    rw [hr₀, hv2]
  have hv' : Point.evaluate O (a.left.appLE D0 O hpre plChartS0) v =
      Point.evaluate D0 plChartS0 (Point.map a v) :=
    complexPoint_evaluate_appLE a hpre plChartS0 v hvO
  change Point.evaluate D0 plChartS0 (Point.map a v) = _
  rw [← hv']
  change a.left.appLE D0 O hpre plChartS0 =
    (Grp.X T ⊗ Pline).left.presheaf.map O.leTop.op (pt.left.appTop.hom χ) *
      pr.left.appLE D0 O le_rfl plChartS0 at hval
  rw [hval, hmul, hc, hr']

end HodgeAtoms

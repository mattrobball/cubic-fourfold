module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Singular.Reduced
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "C₀" => ModuleCat.of ℂ ℂ

/-- A nonzero class on a smooth projective complex curve identifies degree
zero with degree two by cup product. -/
theorem curveCup_bijective_of_ne_zero (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 1 Y.over.hom]
    (w : (TopCat.of (ComplexPoint Y.over)).singularCohomology C₀ ℂ C₀ 2) (hw : w ≠ 0) :
    Function.Bijective ((TopCat.of (ComplexPoint Y.over)).singularCup ℂ
      (λ_ C₀).inv (λ_ C₀).hom 2 0 2 rfl w) := by
  let Z := ComplexPoint Y.over
  let X := TopCat.of Z
  have : IsProper Y.over.hom := inferInstance
  have : T2Space Z := separated_analytic_points_t2 Y.over
  have : CompactSpace Z := proper_analytic_points_compact Y.over
  have : ConnectedSpace Y.over.left := IrreducibleSpace.connectedSpace Y.over.left
  have hp : PathConnectedSpace Z := smoothConnectedProjectiveComplexPointsPathConnected Y.over
  have : PathConnectedSpace ↥X := hp
  obtain ⟨charts, o, _⟩ := complexChartTauOrientation 1 Z
  let cap := X.singularCapLinearMap ℂ (rfl : 2 + 0 = 2) (coefficientFundamentalClass ℂ 2 Z o)
  have hc : Function.Bijective cap := by
    change Function.Bijective (fun a => X.singularCapLinearMap ℂ (rfl : 2 + 0 = 2)
      (coefficientFundamentalClass ℂ 2 Z o) a)
    simp only [TopCat.singularCapLinearMap_apply]
    exact tauCap_capFundamentalClass_bijective (K := ℂ) (M := Z) 2 0 rfl o
  have hd : Module.finrank ℂ (X.singularCohomology C₀ ℂ C₀ 2) = 1 :=
    (LinearEquiv.ofBijective cap hc).finrank_eq.trans (TauCeti.finrank_singularHomology₀_eq_one X)
  let f := X.singularCup ℂ (λ_ C₀).inv (λ_ C₀).hom 2 0 2 rfl w
  let e := X.singularCohomologyZeroOne (k := ℂ)
  have hf : f e = w :=
    (congrArg f (TopCat.singularCohomologyZeroOne_def (k := ℂ) X)).trans
      (Stack.singularCup_unit_right' rfl w)
  have gen (x : X.singularCohomology C₀ ℂ C₀ 0) : ∃ c : ℂ, x = c • e :=
    ⟨_, TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (X := X) (k := ℂ) hp.nonempty.some x⟩
  change Function.Bijective f
  constructor
  · intro x y h
    obtain ⟨c, rfl⟩ := gen x
    obtain ⟨d, rfl⟩ := gen y
    rw [map_smul, map_smul, hf] at h
    exact congrArg (fun a : ℂ => a • e) (smul_left_injective ℂ hw h)
  · intro y
    have hy : y ∈ Submodule.span ℂ {w} := by
      rw [(finrank_eq_one_iff_of_ne_zero w hw).mp hd]
      exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c • e, by rw [map_smul, hf]⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns

public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.raw_product

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open scoped Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The Gysin map of the center, written as a finite sum over the support of the pulled back class,
is the linear Gysin map on total ordinary cohomology. -/
theorem basePush_eq_gysinTotal
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let FC := ComplexPoint cn.1.over
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective YZ.hom :=
      closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
    letI : SmoothOfRelativeDimension (n - r) YZ.hom := inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
    letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
    letI : T2Space (ComplexPoint YZ) := IsProjective.complexPoint_t2Space
    letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
    letI : CompactSpace (ComplexPoint YZ) := IsProjective.complexPoint_compactSpace
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint YZ)
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint YZ)
    let inclusion : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
    let push (v : HC) : HX :=
      let a := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) v
      ∑ d ∈ a.support, DirectSum.of _ (d + 2 * r)
        (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
          (ComplexPoint YZ) (ComplexPoint X.over) oZ oX (TopCat.ofHom (Point.continuousMap inclusion))
          d (d + 2 * r) (by omega) (a d))
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX' := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ' := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
    let gysOrd : HC →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ' oX' iotaTop k (k + 2 * r) (by omega))
    push = ⇑gysOrd := by
  intro cn HX YZ HC
  letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  letI : SmoothOfRelativeDimension (n - r) YZ.hom := inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
  letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
  letI : T2Space (ComplexPoint YZ) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
  letI : CompactSpace (ComplexPoint YZ) := IsProjective.complexPoint_compactSpace
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint YZ)
  letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  letI : T2Space (ComplexPoint cn.1.over) := inferInstanceAs (T2Space (ComplexPoint YZ))
  letI : CompactSpace (ComplexPoint cn.1.over) := inferInstanceAs (CompactSpace (ComplexPoint YZ))
  intro FC oX oZ inclusion push iotaTop oX' oZ' gysOrd
  have hi : iotaTop = TopCat.ofHom (Point.continuousMap inclusion) := by
    change TopCat.ofHom (Point.continuousMap (𝟙 YZ ≫ inclusion)) = _
    rw [Category.id_comp]
  funext v
  have hpb : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) v = v :=
    masterCenterNormalData_pullback_apply X I r hr codimension v
  refine Eq.trans ?_ (gysinTotal_eq_sum oZ' oX' iotaTop (2 * r) (by omega) v).symm
  rw [hi]
  dsimp only [push]
  rw [hpb]
  rfl

end HodgeAtoms

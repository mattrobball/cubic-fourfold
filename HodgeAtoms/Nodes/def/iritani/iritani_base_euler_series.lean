module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [hZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

include hrn in
/-- The raw Euler series of the base Fourier image in powers of 𝔮⁻¹. The
Chern polynomial is formed on the actual dual conormal bundle. The pushforward
uses the complex orientations and the closed immersion of the center. -/
@[blueprint "iritani_base_euler_series"]
def iritaniBaseEulerSeries :
    PowerSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) :=
  let cn := masterCenterNormalData X I r hr codimension
  let Z := Over.mk (I.subschemeι ≫ X.over.hom)
  let Y := cn.1.over
  let F := ComplexPoint Y
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HC := OrdinaryCohomologyRing F ℂ
  let N := cn.2.2.2.2.2.2.1
  let c := algebraicBundleChernClass Y r N ℂ
  let e (ν : ℕ) : Polynomial HC :=
    ∑ i : Fin (r + 1),
      Polynomial.C (c (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
        ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) ^ (r - i.val)
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective Z.hom :=
    closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  letI : SmoothOfRelativeDimension (n - r) Z.hom := hZ
  letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
  letI : T2Space (ComplexPoint Z) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
  letI : CompactSpace (ComplexPoint Z) := IsProjective.complexPoint_compactSpace
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint Z)
  let oX := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ := complexChartTauOrientationData (n - r) (ComplexPoint Z)
  let ι : Z ⟶ X.over := Over.homMk I.subschemeι rfl
  let push (v : HC) : HX :=
    let a := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) v
    ∑ d ∈ a.support, DirectSum.of _ (d + 2 * r)
      (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
        (ComplexPoint Z) (ComplexPoint X.over) oZ oX (TopCat.ofHom (Point.continuousMap ι))
        d (d + 2 * r) (by omega) (a d))
  PowerSeries.mk fun k : ℕ =>
    if k = 0 then 1 else
      let product := ((List.range (k - 1)).map fun i => e (i + 1)).prod
      ∑ m ∈ product.support,
        LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • push (product.coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k)

/-- Coefficient formula for the unnormalized Euler series, including the
empty Euler product in the coefficient of 𝔮⁻¹. -/
theorem iritaniBaseEulerSeries_def :
    iritaniBaseEulerSeries X I n r hr hrn codimension = (
      let cn := masterCenterNormalData X I r hr codimension
      let Z := Over.mk (I.subschemeι ≫ X.over.hom)
      let Y := cn.1.over
      let F := ComplexPoint Y
      let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
      let HC := OrdinaryCohomologyRing F ℂ
      let N := cn.2.2.2.2.2.2.1
      let c := algebraicBundleChernClass Y r N ℂ
      let e (ν : ℕ) : Polynomial HC :=
        ∑ i : Fin (r + 1),
          Polynomial.C (c (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
            ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) ^ (r - i.val)
      letI : IsProjective X.over.hom := X.projective
      letI : IsProjective Z.hom :=
        closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
      letI : SmoothOfRelativeDimension (n - r) Z.hom := hZ
      letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
      letI : T2Space (ComplexPoint Z) := IsProjective.complexPoint_t2Space
      letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
      letI : CompactSpace (ComplexPoint Z) := IsProjective.complexPoint_compactSpace
      letI := complexChartRealCharts n (ComplexPoint X.over)
      letI := complexChartRealCharts (n - r) (ComplexPoint Z)
      let oX := complexChartTauOrientationData n (ComplexPoint X.over)
      let oZ := complexChartTauOrientationData (n - r) (ComplexPoint Z)
      let ι : Z ⟶ X.over := Over.homMk I.subschemeι rfl
      let push (v : HC) : HX :=
        let a := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) v
        ∑ d ∈ a.support, DirectSum.of _ (d + 2 * r)
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint Z) (ComplexPoint X.over) oZ oX (TopCat.ofHom (Point.continuousMap ι))
            d (d + 2 * r) (by omega) (a d))
      PowerSeries.mk fun k : ℕ =>
        if k = 0 then 1 else
          let product := ((List.range (k - 1)).map fun i => e (i + 1)).prod
          ∑ m ∈ product.support,
            LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • push (product.coeff m)) *
              LaurentPolynomial.T ((m : ℤ) - k)) := by rfl

end HodgeAtoms

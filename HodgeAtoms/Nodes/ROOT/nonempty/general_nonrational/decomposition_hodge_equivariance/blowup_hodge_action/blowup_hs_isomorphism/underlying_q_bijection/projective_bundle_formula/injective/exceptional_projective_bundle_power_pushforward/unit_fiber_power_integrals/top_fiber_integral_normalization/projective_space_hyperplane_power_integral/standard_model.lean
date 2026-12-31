module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H1k
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.projective_space_hyperplane_power_integral.iso_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.projective_space_hyperplane_power_integral.top_chern_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.projective_space_hyperplane_power_integral.product_with_point

public section

open AlgebraicGeometry CategoryTheory Limits AlgebraicTopology
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

open BidegProj in
/-- If a complex scheme `Y` with an invertible sheaf `L` is isomorphic over `ℂ` to
`Proj ℂ[X₀, …, X_n]` with `𝒪(1)`, then the top power of the rational first Chern class of `L`
takes the value one on the rational fundamental class of `Y`. -/
theorem topChernPower_kronecker_eq_one_of_standard (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom]
    [SmoothOfRelativeDimension n Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : InvertibleSheaf Y.left)
    (φ : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≅ Y.left)
    (hφ : φ.hom ≫ Y.hom = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    (h : Nonempty ((Scheme.Modules.pullback φ.hom).obj L.obj ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 1)) :
    ((TopCat.of (ComplexPoint Y)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * n)
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint Y))
          ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
              (algebraicLineBundleFirstChernClass Y n L)))).1 n)).hom
        (rationalFundamentalClass n Y) = 1 := by
  have hP0 : IsIso (P 0).hom := isIso_projectiveZero_hom
  let φ' : (P n).left ≅ Y.left := φ
  have hφ' : φ'.hom ≫ Y.hom = (P n).hom := hφ
  have h' : Nonempty ((Scheme.Modules.pullback φ'.hom).obj L.obj ≅ (O1k n).obj) := h
  let X : Over (Spec (CommRingCat.of ℂ)) := Over.mk (pullback.fst (P n).hom (P 0).hom ≫ (P n).hom)
  let p : X.left ≅ (P n).left := asIso (pullback.fst (P n).hom (P 0).hom)
  let e : X ≅ Y := Over.isoMk (p ≪≫ φ') (by
    rw [Iso.trans_hom, Category.assoc, hφ']; rfl)
  have : AlgebraicGeometry.IsIntegral X.left := hW_int n 0
  have : SmoothOfRelativeDimension n X.hom := hW_smooth n 0
  have : IsProjective X.hom := by
    have hc := isProjective_comp_iso (p ≪≫ φ') (h := Y.hom) inferInstance
    rwa [Iso.trans_hom, Category.assoc, hφ'] at hc
  have : IsLocallyNoetherian X.left := instWNoeth n 0
  have : IsProper (X.left ↘ Spec (CommRingCat.of ℂ)) := instWProper n 0
  have : T2Space (ComplexPoint X) := inferInstance
  have : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (ComplexPoint X)
  have hL : Nonempty (((InvertibleSheaf.pullback e.hom.left).obj L).obj ≅ (H1k n 0).obj) := by
    obtain ⟨u⟩ := h'
    exact ⟨((Scheme.Modules.pullbackComp p.hom φ'.hom).symm.app L.obj) ≪≫
      (Scheme.Modules.pullback p.hom).mapIso u⟩
  refine (topChernPower_kronecker_of_iso n X Y e (H1k n 0) L hL).symm.trans ?_
  refine (topChernPower_kronecker_eq_degree n X (H1k n 0)).trans ?_
  exact (congrArg (fun z : ℤ => (z : ℚ)) (degree_hyperplanePower_product_point n)).trans Int.cast_one

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.integral_nonzero
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.rational_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import Hironaka.Scheme.Smooth.BlowUpSmooth
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (I).blowUpπ ≫ (X).hom)

/-- The negative ordinary exceptional class restricts to the relative hyperplane
class, which is nonzero on every fibre over the centre. -/
theorem masterExceptionalHyperplane_restriction
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over S), ModObj G.X Pline} (g : degenerationGeometry X I model) :
    let j : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let p := masterExceptionalHyperplaneClass X I g
    (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap j)) 2).hom
      (masterExceptionalDivisorClass X I g) = -p ∧
    ∀ z : ComplexPoint Z[X,I], TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.subtypeVal {x : ComplexPoint D[X,I] |
        Point.continuousMap (masterExceptionalProj X I) x = z})) 2 p ≠ 0 := by
  intro j p
  obtain ⟨n, s, _, hsn, hn, hs, hc⟩ := smoothCenter_uniformCodimension_dimensions X I r
    fun z => let ⟨m, hm, hmr⟩ := hcodim z; ⟨m, r, le_rfl, hm, hmr⟩
  have eq : s = r := by
    let z := Classical.arbitrary I.subscheme
    obtain ⟨m, hm, hmr⟩ := hcodim z
    obtain ⟨l, hl, hls⟩ := hc z
    have h : m = l := by exact_mod_cast hm.trans hl.symm
    have h' : m + r = l + s := by exact_mod_cast hmr.trans hls.symm
    omega
  subst s
  have hdim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (n := n) X.hom,
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (n := n - r) (I.subschemeι ≫ X.hom), ← Nat.cast_add, Nat.sub_add_cancel hsn]
  haveI : IsProjective (I.blowUpπ ≫ X.hom) := (blowup_projectivity (X := X) I).2
  haveI : IsProjective Bl[X,I].hom := inferInstanceAs (IsProjective (I.blowUpπ ≫ X.hom))
  haveI : IsProper D[X,I].hom :=
    inferInstanceAs (IsProper (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom))
  haveI : SmoothOfRelativeDimension n Bl[X,I].hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.hom n r I hsn
  haveI : SmoothOfRelativeDimension (n - 1) D[X,I].hom :=
    smoothOfRelativeDimension_exceptional X.hom n r I hsn
  haveI : T2Space (ComplexPoint Bl[X,I]) := separated_analytic_points_t2 Bl[X,I]
  haveI : CompactSpace (ComplexPoint Bl[X,I]) := proper_analytic_points_compact Bl[X,I]
  haveI : SecondCountableTopology (ComplexPoint Bl[X,I]) :=
    generalAnalyticLineBundle_finite_type_second_countable Bl[X,I]
  haveI ht : T2Space (ComplexPoint D[X,I]) := separated_analytic_points_t2 D[X,I]
  haveI : CompactSpace (ComplexPoint D[X,I]) := proper_analytic_points_compact D[X,I]
  haveI hsc : SecondCountableTopology (ComplexPoint D[X,I]) :=
    generalAnalyticLineBundle_finite_type_second_countable D[X,I]
  let L := g.ordinaryCartier.toInvertibleSheaf
  let A := (InvertibleSheaf.pullback j.left).obj L
  let B := (InvertibleSheaf.pullback j.left).obj L.dual
  have hdual : algebraicLineBundleFirstChernClass D[X,I] (n - 1) B =
      -algebraicLineBundleFirstChernClass D[X,I] (n - 1) A :=
    (algebraicLineBundleFirstChernClass_eq_of_iso D[X,I] (n - 1)
      (InvertibleSheaf.pullbackDualIso j.left L)).trans
        (algebraicLineBundleFirstChernClass_dual D[X,I] (n - 1) A)
  have hp : p = complexIntegralClass (TopCat.of (ComplexPoint D[X,I])) 2
      (algebraicLineBundleFirstChernClass D[X,I] (n - 1) A) :=
    (masterExceptionalHyperplaneClass_eq X I g).trans
      (complexIntegralClass_algebraicLineBundleFirstChernClass D[X,I] (n - 1) A).symm
  rw [hp]
  constructor
  · rw [masterExceptionalDivisorClass_eq,
      ← complexIntegralClass_algebraicLineBundleFirstChernClass Bl[X,I] n L.dual,
      complexIntegralClass_singularCohomologyMap,
      algebraicLineBundleFirstChernClass_pullback D[X,I] Bl[X,I] (n - 1) n j L.dual,
      hdual, complexIntegralClass_neg]
  · intro z
    rw [complexIntegralClass_singularCohomologyMap]
    apply complexIntegralClass_ne_zero_of_rational
    rw [← cohomologyMap_integralToRationalCohomology]
    have hline : algebraicLineBundleFirstChernClass D[X,I] (n - 1) B.dual =
        algebraicLineBundleFirstChernClass D[X,I] (n - 1) A := by
      rw [algebraicLineBundleFirstChernClass_dual, hdual, neg_neg]
    rw [← hline]
    exact exceptional_power_basis_hyperplane_comparison_fiber_power_nonzero
      X.hom n r I hr hsn hdim ht hsc z ⟨0, by omega⟩

end HodgeAtoms

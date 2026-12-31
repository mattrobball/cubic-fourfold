module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.descendant_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Invariance of the ordinary fundamental-solution inputs under the transported
Hodge group action. The pairing follows from the three-point unit identity. -/
theorem ordinaryFundamentalSolutionInputs_invariant
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    let c := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    ∀ pt, let g : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := (c.symm.trans ((E.symm.trans
      (hodgeGroupComplexPointActionHom H D pt)).trans E)).trans c
    g 1 = 1 →
    (∀ x y, B (g x) (g y) = B x y) ∧
    ∀ d k w y, cor d k (w.map g) (g y) = cor d k w y := by
  intro H D E c pt g h1
  let V := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  have hinv (n : ℕ) (b : Fin n → ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v : Fin n → V) :
      complexDescendantCorrelator Y n b d (g ∘ v) = complexDescendantCorrelator Y n b d v := by
    have he := eulerBetti_descendant_invariant Y pt n b d (fun i => c.symm (v i))
    have hv : (fun i => c (c.symm (v i))) = v := funext fun i => c.apply_symm_apply (v i)
    exact he.trans (congrArg (complexDescendantCorrelator Y n b d) hv)
  have hc (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (w : List V) (y : V) :
      cor d k (w.map g) (g y) = cor d k w y := by
    have hw (n : ℕ) (u : Fin n → V) :
        cor d k ((List.ofFn u).map g) (g y) = cor d k (List.ofFn u) y := by
      rw [List.map_ofFn, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn,
        ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn, ← Fin.comp_snoc]
      exact hinv _ _ _ _
    simpa only [List.ofFn_get] using hw _ w.get
  refine ⟨?_, hc⟩
  intro x y
  have hu := (ordinaryFundamentalSolutionInputs_unique_and_unit Y).2 B cor hIn
  simpa only [List.map_cons, List.map_nil, h1, hu] using hc 0 0 [1, x] y

end HodgeAtoms

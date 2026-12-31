module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Data.FunLike.Fintype
public import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

set_option quotPrecheck false


/-- The blowup of a smooth projective complex variety along a smooth integral center of
positive codimension, as a smooth projective complex variety. -/
noncomputable def smoothCenterBlowupVariety
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    SmoothProjectiveComplexVariety :=
  let nX := TopologicalSpace.dim X.over.left
  let hSmooth := smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom nX I
  letI : SmoothOfRelativeDimension nX (I.blowUpπ ≫ X.over.hom) := hSmooth
  let integralBlowup : IsIntegral I.blowUp := by
    let : IsLocallyNoetherian X.over.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    have properCenter : I.support ≠ ⊤ := by
      intro h
      let : IsIso I.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot I).2
        (Scheme.IdealSheafData.support_eq_top_iff.1 h)
      let z : I.subscheme := Classical.choice (inferInstance : Nonempty I.subscheme)
      obtain ⟨m, hm, hmr⟩ := hcodim z
      have hz : Order.coheight (I.subschemeι z) = Order.coheight z :=
        I.subschemeι.homeomorph.isOpenEmbedding.coheight_eq I.subschemeι
      have heq : m + r = m := by exact_mod_cast hmr.trans (hz.trans hm.symm)
      omega
    exact Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
      (Scheme.BlowUpSequence.cons X.over.left I (Scheme.BlowUpSequence.nil I.blowUp))
      (fun i => by
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
        subst i
        exact properCenter)
  { scheme := I.blowUp
    isIntegral := integralBlowup
    structureMap := I.blowUpπ ≫ X.over.hom
    smooth := SmoothOfRelativeDimension.smooth nX _
    projective := (blowup_projectivity (X := X.over) I).2 }

section




end

end HodgeAtoms

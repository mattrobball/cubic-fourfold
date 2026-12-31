module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_heights
import Hironaka.Scheme.BlowUp.Glue.Trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import Hironaka.Scheme.BlowUpSequence.SmoothCenter

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Properties of the actual center and actual blowup scheme needed by the section factor. -/
@[blueprint "seidel_fixed_variety_properties"]
theorem seidelFixedVarietyProperties
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    IsProjective (I.subschemeι ≫ X.hom) ∧
    AlgebraicGeometry.IsIntegral I.blowUp ∧ Smooth (I.blowUpπ ≫ X.hom) ∧
    IsProjective (I.blowUpπ ≫ X.hom) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact closedSubscheme_isProjective ℂ X.hom I.subschemeι
  · -- The blowup is integral: the ideal is nonzero (codimension at least two), so the
    -- generic point of `X` lies off its support, over which the blowup is an isomorphism.
    have hI_ne : I ≠ ⊥ := by
      intro hIbot
      obtain ⟨z⟩ : Nonempty I.subscheme := inferInstance
      obtain ⟨m, hm1, hm2⟩ := hcodim z
      haveI : IsIso I.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot I).mpr hIbot
      have hco : Order.coheight (I.subschemeι z) = Order.coheight z := by
        simpa using coheight_iso (asIso I.subschemeι) z
      rw [hco, ← hm1] at hm2
      have hmr : m + r = m := by exact_mod_cast hm2
      omega
    have hη : genericPoint X.left ∉ I.support := by
      intro h
      apply hI_ne
      apply Scheme.IdealSheafData.support_eq_top_iff.mp
      apply le_antisymm le_top
      exact (genericPoint_spec X.left).mem_closed_set_iff I.support.isClosed |>.mp h
    obtain ⟨y, -⟩ := exists_π_eq_of_notMem_support I hη
    rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral X.left I with hE | hInt
    · exact (hE.false y).elim
    · exact hInt
  · obtain ⟨nX, hnX⟩ := Smooth.exists_smoothOfRelativeDimension X.hom
    letI : SmoothOfRelativeDimension nX X.hom := hnX
    exact smooth_blowUpπ_comp_of_smooth X.hom nX I
  · exact (blowup_projectivity I).2

end HodgeAtoms

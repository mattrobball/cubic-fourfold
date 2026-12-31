module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.components
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.Smooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.PicardFunctorPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor

/-! # The components of a genus-zero prestable curve over an algebraically closed field -/

public section
open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]

/-- Over an algebraically closed field, every component of the blowup of a genus-zero prestable curve at its
nodes is a projective line. -/
theorem exists_iso_projectiveLine_blowupComponent [IsAlgClosed K] (hX : GenusZero (X ↘ Spec (.of K)))
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    ∃ e : (X.blowupComponent v).toScheme ≅ projectiveLine K, e.hom.IsOver (Spec (.of K)) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
  have : IsSeparated (X ↘ Spec (.of K)) := inferInstance
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace (X ↘ Spec (.of K))).mp inferInstance
  have hs := subsingleton_cohomology_blowupComponent X
    (subsingleton_cohomology_one_of_genusZero (X ↘ Spec (.of K)) hX) v
  have := smoothOfRelativeDimension_one_blowupComponent X v
  have := SmoothOfRelativeDimension.smooth 1 ((X.blowupComponent v).toScheme ↘ Spec (.of K))
  have : IsProper ((X.blowupComponent v).toScheme ↘ Spec (.of K)) := inferInstance
  have := Scheme.IsCurveOver.of_smooth K (X.blowupComponent v).toScheme
  have := isDiscreteValuationRing_stalk_of_smooth (X := (X.blowupComponent v).toScheme) K
  have : CompactSpace (X.blowupComponent v).toScheme :=
    (quasiCompact_iff_compactSpace ((X.blowupComponent v).toScheme ↘ Spec (.of K))).mp inferInstance
  obtain ⟨s, hsec⟩ := Stacks.PicardFunctor.exists_section_of_isAlgClosed K
    ((X.blowupComponent v).toScheme ↘ Spec (.of K))
  exact (X.blowupComponent v).toScheme.exists_iso_projectiveLine_of_genus_eq_zero_of_section
    Module.finrank_zero_of_subsingleton hsec

end HodgeAtoms.Stack

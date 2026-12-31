module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.Projective
public import Hironaka.Scheme.Resolution.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite.projective_base_bridge.projective_bundle_finite_presentation

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/- Hironaka's projectivity field has the Grothendieck-projective interface. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite.projective_base_bridge"]
theorem hironakaGrothendieckProjectiveToHC
    (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsProjective X.hom]
    {Y : AlgebraicGeometry.Scheme} (f : Y ⟶ X.left)
    [AlgebraicGeometry.IsGrothendieckProjective f] :
    AlgebraicGeometry.IsProjective f := by
  obtain ⟨E, hqcoh, hft, i, hi, hcomp⟩ :=
    AlgebraicGeometry.IsGrothendieckProjective.exists_isClosedImmersion (f := f)
  have := hqcoh
  have := hft
  have := hi
  have hproj : AlgebraicGeometry.IsProjective E.projectiveBundleπ :=
    projective_bundle_finite_presentation X.left X.hom E
  obtain ⟨P⟩ := hproj.nonempty_presentation
  have := P.isClosedImmersion
  exact ⟨⟨{
    ambientDimension := P.ambientDimension
    immersion := i ≫ P.immersion
    isClosedImmersion := inferInstance
    immersion_toBase := by rw [Category.assoc, P.immersion_toBase, hcomp]
  }⟩⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite"]
theorem hironakaResolutionHCProjectiveComposite
    (k : ℕ) (X : AlgebraicGeometry.AlgScheme ℂ)
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (_hXdim : topologicalKrullDim X.left = (k : WithBot ℕ∞))
    (S : X.left.BlowUpSequence)
    (_hS : AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution S) :
    AlgebraicGeometry.IsProjective S.composite := by
  have hProjective : AlgebraicGeometry.IsProjective (Over.mk X.hom).hom := by
    simpa using (inferInstance : AlgebraicGeometry.IsProjective X.hom)
  have hNoetherian : AlgebraicGeometry.IsNoetherian X.left :=
    @AlgebraicGeometry.isNoetherian_of_isProjective (Over.mk X.hom) hProjective
  have hGrothendieck : AlgebraicGeometry.IsGrothendieckProjective S.composite :=
    @AlgebraicGeometry.Scheme.BlowUpSequence.isProjective_composite X.left hNoetherian S
  exact @hironakaGrothendieckProjectiveToHC X inferInstance S.last S.composite hGrothendieck

end HodgeAtoms

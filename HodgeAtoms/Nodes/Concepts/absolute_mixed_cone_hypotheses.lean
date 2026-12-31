module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- Compatible theories on the induced absolute mixed diagram have all
the geometric data required to form their equivariant virtual class. -/
theorem absoluteMixedConeHypotheses {K : Type} [Field K]
    {t : ℕ} {Q : StackOver (Spec (CommRingCat.of K))}
    {q : StackOver.Hom Q
      (quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))))}
    {v d : ℤ} {r₁ r₀ : ℕ} {h : EdidinGrahamChowComparisons q v d}
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces q) h 0 r₁ r₀)
    (hA : A.diagram = (absoluteEdidinGrahamMixedSpaces q).inducedDiagram v d) :
    Nonempty (EdidinGrahamVirtualConeHypotheses A) := by
  refine ⟨{
    stage := fun a => Classical.choice (relativeBehrendFantechiConePresentation
      (h.mixedDM a) (A.stageBase a) (A.diagram.stage a) (A.stage a)
      (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
        (h.mixedDM a) (A.stageBase a) (A.diagram.stage a) (A.stage a) (A.stageRanks a)))
    common := fun a c => Classical.choice (relativeBehrendFantechiConePresentation
      (h.comparisonDM a c) (A.commonBase a c) (A.diagram.common a c) (A.common a c)
      (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
        (h.comparisonDM a c) (A.commonBase a c) (A.diagram.common a c)
        (A.common a c) (A.commonRanks a c)))
    fstCartesian := fun a c => ?_
    sndCartesian := fun a c => ?_
    fstSmooth := absoluteMixedCommonFst_isRepresentableWith_smooth q
    sndSmooth := absoluteMixedCommonSnd_isRepresentableWith_smooth q }⟩
  · rw [hA]
    exact (inducedDiagram_cartesian (absoluteEdidinGrahamMixedSpaces q) a c).1
  · rw [hA]
    exact (inducedDiagram_cartesian (absoluteEdidinGrahamMixedSpaces q) a c).2

end HodgeAtoms.Stack

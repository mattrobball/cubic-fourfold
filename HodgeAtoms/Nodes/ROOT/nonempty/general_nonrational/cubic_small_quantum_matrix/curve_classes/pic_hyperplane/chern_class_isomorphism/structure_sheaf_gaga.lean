module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_gaga_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.api
import Oka.Topology.Sheaves.Cohomology.ClosedEmbedding

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold

namespace HodgeAtoms

/-- GAGA comparison for the structure sheaf (Serre, §3 no.12, Thm 1), as additive groups:
the algebraic cohomology of `O_Y` agrees with the sheaf cohomology of the middle term of
the exponential sequence on the complex points. -/
@[blueprint "structure_sheaf_gaga"]
theorem structureSheaf_gaga
    (Y : Over (Spec ↧ℂ)) (d q : ℕ) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom] :
    Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit Y.left.ringCatSheaf) q ≃+
      Sheaf.H.{0} (exponentialSequence d (ComplexPoint Y)).X₂ q) := by
  let hLFT : LocallyOfFiniteType Y.hom := inferInstance
  let : Y.left.Over (Spec (.of ℂ)) := ⟨Y.hom⟩
  let X := schemeLFTOfOverComplex Y hLFT
  let O : SheafOfModules.{0} X.obj.left.toLocallyRingedSpace.ringSheaf :=
    SheafOfModules.unit Y.left.ringCatSheaf
  let : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit Y.left.ringCatSheaf) q) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ Y.left
      (SheafOfModules.unit Y.left.ringCatSheaf) q
  obtain ⟨e, he⟩ := (coherent_gaga_equiv Y hLFT q).1
  let g := ComplexAnalytic.gagaMapₗ (X := X) O q
  have hg : Function.Bijective g := he ▸ e.bijective
  obtain ⟨t, ht⟩ := projectiveAnalytificationComplexPointsHomeomorph Y hLFT
  obtain ⟨i⟩ := smoothAnalytificationModulesOnComplexPoints Y d hLFT t ht O
  let b := complexPointEvaluationHom Y d
  obtain ⟨evaluationIso⟩ := complexPointEvaluationPullbackAbelianIso Y d O
  let unitIso := (SheafOfModules.toSheaf _).mapIso b.pullbackModulesUnitIso
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))
  have middleIso :
      (SheafOfModules.toSheaf _).obj
          (SheafOfModules.unit (complexPointLocallyRingedSpace Y d).ringSheaf) ≅
        (exponentialSequence d (ComplexPoint Y)).X₂ := by
    rw [exponentialSequence_X₂]
    exact (sheafCompose J (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).mapIso
      (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint Y)).symm
  let h := (Sheaf.functorH J q).mapIso (i ≪≫ evaluationIso.symm ≪≫ unitIso ≪≫ middleIso)
  let f : (ComplexAnalytic.analytification.obj X).toLocallyRingedSpace.toTopCat ⟶
      TopCat.of (ComplexPoint Y) := (TopCat.isoOfHomeo t).hom
  have hf : Topology.IsClosedEmbedding f := t.isClosedEmbedding
  let j := TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv (f := f) hf
    ((ComplexAnalytic.analytificationModules X).obj O).toAb q
  exact ⟨(AddEquiv.ofBijective g.toAddMonoidHom hg).trans
    (j.trans h.addCommGroupIsoToAddEquiv)⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The explicit finite-dimensional projective presentation carried by `V` yields a
Grothendieck-projective presentation of that same structure morphism.  The finite coordinate set
`Fin (d + 1)` in `HodgeConjecture.AlgebraicGeometry.IsProjective.nonempty_presentation` gives the finite-type module required by
`IsGrothendieckProjective`; no additional projectivity witness is part of this statement. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.smooth_projective_to_grothendieck_projective"]
theorem smoothProjectiveComplexVariety_isGrothendieckProjective
    (V : SmoothProjectiveComplexVariety) :
    IsGrothendieckProjective V.structureMap := by
  obtain ⟨P⟩ := (inferInstance : IsProjective V.structureMap).nonempty_presentation
  let := P.isClosedImmersion
  let c := HodgeAtoms.canonicalProjectiveSpaceBundleComparison
    (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))
  let D := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent
    (Spec (CommRingCat.of ℂ))).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
        (Spec (CommRingCat.of ℂ)) (Fin (P.ambientDimension + 1))).dual
  have hw : CategoryTheory.CategoryStruct.comp c.hom.left
      (@Scheme.Modules.projectiveBundleπ _ D.obj D.property) =
      ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) :=
    CategoryTheory.Over.w c.hom
  refine ⟨⟨D.obj, D.property, ?_,
    CategoryTheory.CategoryStruct.comp P.immersion c.hom.left, inferInstance, ?_⟩⟩
  · exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
        (Spec (CommRingCat.of ℂ)) (Fin (P.ambientDimension + 1))).dual
  · rw [CategoryTheory.Category.assoc, hw]
    exact P.immersion_toBase

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The last component of `tangentFirstChernClass`, applied to an integral homology class,
is the singular Kronecker pairing of the cochain-model first Chern class of the dual
canonical (determinant tangent) line bundle with the homology comparison image. -/
theorem tangentFirstChernClass_snd_snd_apply (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom]
    [SmoothOfRelativeDimension d Y.hom]
    (s : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :
    (tangentFirstChernClass Y d).2.2 s =
      ((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
          (@algebraicLineBundleFirstChernClass Y d _ _
            (@ComplexPoint.secondCountableTopology Y _ _
              (SmoothOfRelativeDimension.smooth d Y.hom))
            ⟨(ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf),
              (determinant_tangent_iso_dual_canonical Y d).2⟩))).hom
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2 s) := by
  rfl

end HodgeAtoms

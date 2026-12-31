module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open CategoryTheory

namespace HodgeAtoms

/-- Let `V` be a smooth connected projective variety over `ℂ`, and let `i : W ⟶ V`
be a closed immersion. If `W` is smooth over `ℂ` and irreducible, then its structure
morphism is smooth and projective, and `W` is connected; hence it is a smooth
connected projective variety over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective"]
theorem smoothConnectedProjective_of_closedImmersion
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    {W : AlgebraicGeometry.Scheme} (i : W ⟶ V.scheme)
    [AlgebraicGeometry.IsClosedImmersion i]
    [AlgebraicGeometry.Smooth (i ≫ V.structureMap)]
    [IrreducibleSpace W] :
    ∃ (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (e : Y.scheme ≅ W),
      e.hom ≫ i ≫ V.structureMap = Y.structureMap := by
  let projectiveComposite : AlgebraicGeometry.IsProjective (i ≫ V.structureMap) :=
    HodgeAtoms.closedSubscheme_isProjective ℂ V.structureMap i
  have integralW : AlgebraicGeometry.IsIntegral W := by
    apply (AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced W).mpr
    constructor
    · infer_instance
    · have hSpecRed : AlgebraicGeometry.IsReduced
          (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := by
        rw [AlgebraicGeometry.affine_isReduced_iff]
        infer_instance
      exact AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth (i ≫ V.structureMap)
  let : AlgebraicGeometry.IsIntegral W := integralW
  let : AlgebraicGeometry.IsProjective (i ≫ V.structureMap) := projectiveComposite
  refine ⟨{ scheme := W, structureMap := i ≫ V.structureMap }, Iso.refl W, ?_⟩
  simp

end HodgeAtoms

module

public import StacksFrontier.AlgebraicGeometry.Quot.CurvesDiagonalUnconditional

public section

open CategoryTheory Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The quasi-compactness input in the proof of Stacks, Tag 0DSQ, before passing
from the isomorphism functor to the diagonal of the stack. -/
theorem curveFamily_isQuasiCompact_isomFunctorProjection
    {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
    (F G : CurveFamily B hZ) (hb : G.base = F.base) :
    Space.IsQuasiCompact B integerBase hZ
      (CurveFamily.isomFunctorProjection F G (G.toBase.hom ≫ yoneda.map (eqToHom hb))) := by
  have hlim := C1590Private.isLimitPreserving_curvesFiberedCategory B hZ
  have halg := C1590Private.curveIsomFunctorsAlgebraic_of_curveMorFunctorsAlgebraic B hZ
    (C1590Private.curveMorFunctorsAlgebraic_of_projectiveMorFunctorsBounded B hZ
      (C1590Private.projectiveMorFunctorsBounded_of_projectiveSpaceHilbertModelsBounded B hZ
        (C1590Private.projectiveSpaceHilbertModelsBounded B hZ)))
  exact CurveFamily.isQuasiCompact_isomFunctorProjection_of_affine F G hb (halg F G hb)
    fun F' G' hb' haff => CurveFamily.isQuasiCompactSpace_isomFunctor_of_isLimitPreserving hlim
      (fun F'' G'' hb'' ha hn =>
        CurveFamily.isQuasiCompact_isomFunctorProjection_of_projectiveCharts
          (fun F₀ G₀ hb₀ ha₀ hn₀ Z₁ Z₂ q₁ q₂ e₁ e₂ he₁ he₂ hq₁ hq₂ =>
            CurveFamily.isQuasiCompact_isomFunctorProjection_of_isProjectiveMorphism F₀ G₀ hb₀ ha₀
              hn₀ Z₁ Z₂ q₁ q₂ e₁ e₂ he₁ he₂ hq₁ hq₂) F'' G'' hb'' ha hn) F' G' hb' haff

end HodgeAtoms.Stack

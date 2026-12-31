module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- If the structure morphism of a scheme over `Spec ℂ` is proper and smooth of relative
dimension `0`, then the morphism is finite and the scheme is reduced. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_smooth_zero_dim_finite_reduced"]
theorem incidence_smooth_zero_dim_finite_reduced
    (X : Scheme) (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    [IsProper f] [SmoothOfRelativeDimension 0 f] :
    IsFinite f ∧ IsReduced X := by
  have hEtale : Etale f :=
    (Etale.iff_smoothOfRelativeDimension_zero (f := f)).mpr inferInstance
  have hReduced : IsReduced X := by
    have : Smooth f := SmoothOfRelativeDimension.smooth (n := 0) (f := f)
    have : IsReduced (Spec (CommRingCat.of ℂ)) := inferInstance
    exact f.isReduced_of_smooth
  have hFinite : IsFinite f := by
    have : Etale f := hEtale
    have : LocallyQuasiFinite f := by
      constructor
      intro U hU V hV e
      have hE : (f.appLE U V e).hom.Etale := f.etale_appLE hU hV e
      algebraize [(f.appLE U V e).hom]
      have : Algebra.Etale _ _ := RingHom.Etale.toAlgebra hE
      exact (RingHom.quasiFinite_algebraMap).mpr inferInstance
    exact IsFinite.of_isProper_of_locallyQuasiFinite f
  exact ⟨hFinite, hReduced⟩

end HodgeAtoms

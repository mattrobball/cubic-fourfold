module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

/-- Under arbitrary base change of a smooth separated relative curve, the ideal of a
section pulls back isomorphically to the ideal of the induced section. -/
@[blueprint "cartier_section_kernel_base_change"]
theorem cartierSectionKernelBaseChange {Y P X S : Scheme} (q : Y ⟶ X) (g : Y ⟶ P)
    (f : X ⟶ S) (p : P ⟶ S) (sq : IsPullback q g f p)
    [SmoothOfRelativeDimension 1 p] [IsSeparated p]
    [SmoothOfRelativeDimension 1 q] [IsSeparated q]
    (s : S ⟶ P) (t : X ⟶ Y) (hs : s ≫ p = 𝟙 S) (ht : t ≫ q = 𝟙 X)
    (hc : t ≫ g = f ≫ s) :
    t.ker = s.ker.comap g ∧ IsIso (s.ker.pullbackSheafHom g) := by
  have hi : IsClosedImmersion s := Scheme.Hom.isClosedImmersion_of_comp_eq_id s hs
  have hj : IsClosedImmersion t := Scheme.Hom.isClosedImmersion_of_comp_eq_id t ht
  have hsq : IsPullback t f g s := by
    refine IsPullback.of_right ?_ hc sq
    rw [ht, hs]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have he := Scheme.IdealSheafData.ker_eq_comap_of_isPullback s hsq
  refine ⟨he, Scheme.IdealSheafData.isIso_pullbackSheafHom s.ker g ?_ ?_⟩
  · exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s hs ⊤
      (fun _ _ => Set.mem_univ _)
  · rw [← he]
    exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id t ht ⊤
      (fun _ _ => Set.mem_univ _)

end HodgeAtoms

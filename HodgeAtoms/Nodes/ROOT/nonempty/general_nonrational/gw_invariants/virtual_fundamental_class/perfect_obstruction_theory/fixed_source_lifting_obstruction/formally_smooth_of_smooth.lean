module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothFormallySmoothTag

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A smooth morphism of schemes is formally smooth in the sense of infinitesimal lifting
along first-order thickenings with affine target. -/
@[blueprint "formally_smooth_of_smooth"]
theorem formally_smooth_of_smooth {S Y : Scheme.{u}} (q : Y ⟶ S) [Smooth q] :
    TauCeti.AlgebraicGeometry.FormallySmooth q := by
  have h : Stacks.Smooth.FormallySmoothScheme q :=
    Stacks.Smooth.formallySmoothScheme_of_smooth q
  refine ⟨?_⟩
  intro T T' _ i hi g hh w
  have hT : IsAffine T := isAffine_of_isAffineHom (f := i)
  have hthick : Stacks.Thickenings.IsFirstOrderThickening i :=
    ⟨inferInstance, by rw [pow_two]; exact hi.ker_mul_self⟩
  obtain ⟨l, hlq, hli⟩ := h hT inferInstance i hthick g hh w
  exact ⟨l, hli, hlq⟩

end HodgeAtoms

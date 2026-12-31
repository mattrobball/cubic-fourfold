module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections

/-! # Pulling back global sections along a closed immersion -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Pulling back global sections along a closed immersion into an affine scheme is surjective
for a quasi-coherent module whose pullback and pushed-forward pullback are quasi-coherent. -/
theorem surjective_pullbackSectionsLE_top_of_isClosedImmersion
    {X Y : Scheme.{u}} [IsAffine X] (g : Y ⟶ X) [IsClosedImmersion g] (M : X.Modules)
    [M.IsQuasicoherent]
    [((Scheme.Modules.pullback g).obj M).IsQuasicoherent]
    [((Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pullback g).obj M)).IsQuasicoherent] :
    Function.Surjective (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge) := by
  haveI : (((𝟭 X.Modules).obj M).IsQuasicoherent) := inferInstanceAs M.IsQuasicoherent
  haveI : (((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).obj M).IsQuasicoherent) :=
    inferInstanceAs
      (((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pullback g).obj M)).IsQuasicoherent)
  haveI : CategoryTheory.Epi
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) :=
    Stacks.ClosedImmersion.epi_unit_app g M
  have hsurj := Stacks.AlgebraicGeometry.surjective_app_of_epi_of_isAffineOpen
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M) (isAffineOpen_top X)
  intro t
  obtain ⟨s, hs⟩ := hsurj t
  exact ⟨s, by
    rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply]
    exact hs⟩

end HodgeAtoms.Stack

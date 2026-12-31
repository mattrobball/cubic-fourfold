module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Z Y : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Z Y)
  (E : StackFiniteLocallyFreeModule Y)

/-- On big sites the underlying presheaf is obtained by precomposition. -/
theorem stackFiniteLocallyFree_pullback_carrier_val :
    (stackFiniteLocallyFree_pullback p E).carrier.val =
      (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map p) _).obj E.carrier.val := by
  rfl

/-- Scheme realizations of the pullback are computed at the image object. -/
theorem stackFiniteLocallyFree_pullback_pullback
    (x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor) :
    (stackFiniteLocallyFree_pullback p E).pullback x =
      E.pullback ((Pseudofunctor.CoGrothendieck.map p).obj x) := by
  rfl

end HodgeAtoms.Stack

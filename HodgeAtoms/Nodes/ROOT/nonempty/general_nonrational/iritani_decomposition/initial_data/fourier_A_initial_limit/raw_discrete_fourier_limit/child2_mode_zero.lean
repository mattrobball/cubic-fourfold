module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api

public section

namespace HodgeAtoms

/-- At shift `0`, the Iritani Chern multiplier is `1` and translation by `0` is
the identity, so the product is the identity on every localized Borel class. -/
theorem iritaniChernMultiplier_zero_mul_localizedBorelTranslate_zero
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology F ℂ))ˣ)
    (x : LocalizedBorelLoopCohomology F ℂ) :
    (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology F ℂ)) units 0).1.1 *
      localizedBorelTranslate F htriv 0 x = x := by
  rw [iritaniChernMultiplier_zero]
  simp [(trivialActionLocalizedHom_spec F htriv).2.2.2.1]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Hironaka.Scheme.BlowUpSequence.BaseChange
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `genericChartPullbackFiniteGeneric`: finiteness
of a morphism to the spectrum of a field descends along a field
extension. Route: `Spec.map i` for a field homomorphism `i` is
surjective, flat and quasi-compact, so the fppf/fpqc descent for finite
morphisms (`IsFinite.descendsAlong_surjective_inf_flat_inf_quasiCompact`
in TauCeti) applies. BOUND: `IsFinite.descendsAlong_surjective_inf_flat_inf_quasiCompact`
(TauCeti) via `MorphismProperty.of_isPullback_of_descendsAlong`, with flatness and
surjectivity of `Spec.map i` from `flat_and_surjective_specMap` (Hironaka). -/
@[blueprint "generic_chart_pullback_finite_descent"]
theorem genericChartPullbackFiniteDescent {A L : Type u} [Field A] [Field L]
    (i : A →+* L) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (h : IsFinite (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom i)))) :
    IsFinite f := by
  obtain ⟨hflat, hsurj⟩ := flat_and_surjective_specMap i
  have hQ : ((@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
      (Spec.map (CommRingCat.ofHom i)) := by
    refine ⟨⟨hsurj, hflat⟩, ?_⟩
    infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom i))).flip hQ h

end HodgeAtoms.Stack

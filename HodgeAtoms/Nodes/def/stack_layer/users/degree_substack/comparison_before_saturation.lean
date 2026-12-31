module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The comparison isomorphism before saturation -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- The pullback of the descended curve to the big base is isomorphic to the given object's
curve: the pasted pullback of the descended diagram over `T1` and over the big base is the
canonical pullback `C0 x_{T0} T`, and composing with the given isomorphism `e` puts it over the
given curve. -/
@[blueprint "def.stack_layer.users.degree_substack.comparison_before_saturation"]
theorem comparison_before_saturation
    (T0 T1 T : Scheme.{u}) (C0 : Scheme.{u})
    (π0 : C0 ⟶ T0) (φ01 : T1 ⟶ T0)
    (φB : T ⟶ T1) (φ0 : T ⟶ T0)
    (hcomp : φB ≫ φ01 = φ0)
    (X : Scheme.{u})
    (Fbase : X ⟶ T1)
    (iT : X ≅ Limits.pullback π0 φ01)
    (hiT : iT.hom ≫ Limits.pullback.snd π0 φ01 = Fbase)
    (ξtotal : Scheme.{u}) (toBase : ξtotal ⟶ T)
    (e : Limits.pullback π0 φ0 ≅ ξtotal)
    (hebase : e.hom ≫ toBase = Limits.pullback.snd π0 φ0) :
    ∃ eA : Limits.pullback Fbase φB ≅ ξtotal,
      eA.hom ≫ toBase = Limits.pullback.snd Fbase φB := by
  have hsq : IsPullback iT.hom Fbase (Limits.pullback.snd π0 φ01) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hiT, Category.comp_id]⟩
  have hPaste : IsPullback
      (Limits.pullback.fst Fbase φB ≫ (iT.hom ≫ Limits.pullback.fst π0 φ01))
      (Limits.pullback.snd Fbase φB) π0 φ0 := by
    have h1 := (IsPullback.of_hasPullback Fbase φB).paste_horiz hsq
    have h2 := h1.paste_horiz (IsPullback.of_hasPullback π0 φ01)
    have hG : (φB ≫ 𝟙 _) ≫ φ01 = φ0 := by rw [Category.comp_id]; exact hcomp
    rw [hG] at h2
    exact h2
  let ePrelim : Limits.pullback Fbase φB ≅ Limits.pullback π0 φ0 :=
    hPaste.isoIsPullback _ _ (IsPullback.of_hasPullback π0 φ0)
  have h1 : ePrelim.hom ≫ Limits.pullback.snd π0 φ0 = Limits.pullback.snd Fbase φB :=
    IsPullback.isoIsPullback_hom_snd _ _ hPaste (IsPullback.of_hasPullback π0 φ0)
  refine ⟨ePrelim ≪≫ e, ?_⟩
  calc (ePrelim ≪≫ e).hom ≫ toBase
      = (ePrelim.hom ≫ e.hom) ≫ toBase := rfl
    _ = ePrelim.hom ≫ (e.hom ≫ toBase) := Category.assoc _ _ _
    _ = ePrelim.hom ≫ Limits.pullback.snd π0 φ0 := by rw [hebase]
    _ = Limits.pullback.snd Fbase φB := h1

end HodgeAtoms.Stack

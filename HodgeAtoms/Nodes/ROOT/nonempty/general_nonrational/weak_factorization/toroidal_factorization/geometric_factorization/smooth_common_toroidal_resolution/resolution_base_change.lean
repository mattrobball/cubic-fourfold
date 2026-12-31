module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.blowup_pullback_last
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Resolution.Algebraic.Kol07.Thm36.LastIsoTransport

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The functorial resolution commutes with smooth morphisms of integral complex varieties: the
resolution of the source is the fibre product of the resolution of the target with the source. -/
@[blueprint "functorial_resolution_smooth_base_change"]
theorem functorialResolution_exists_isPullback {X Y : Scheme} [X.Over 𝐒] [Y.Over 𝐒]
    [LocallyOfFiniteType (X ↘ 𝐒)] [QuasiCompact (X ↘ 𝐒)] [IsSeparated (X ↘ 𝐒)]
    [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType (Y ↘ 𝐒)] [QuasiCompact (Y ↘ 𝐒)] [IsSeparated (Y ↘ 𝐒)]
    [AlgebraicGeometry.IsIntegral Y] (h : Y ⟶ X) [h.IsOver 𝐒] [Smooth h] :
    ∃ L : ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last ⟶
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).last,
      IsPullback L ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite h := by
  have hX : X.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral X
  have hY : Y.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral Y
  have e := (Hironaka.Resolution.BR_pullback_smooth_of_class X hX Y hY h).2
  obtain ⟨L, hL⟩ := blowUpSequence_exists_isPullback_last
    ((Hironaka.Resolution.BRFunctor ℂ).seq X) h _ rfl
  revert e
  generalize (Hironaka.Resolution.BRFunctor ℂ).seq Y = T
  rintro rfl
  set P := ((Hironaka.Resolution.BRFunctor ℂ).seq X).pullback h
  have h1 : IsPullback (Hironaka.Sequence.eraseEmptyLastIso P).hom P.eraseEmpty.composite
      P.composite (𝟙 Y) :=
    IsPullback.of_horiz_isIso
      ⟨by rw [Hironaka.Sequence.eraseEmptyLastIso_hom_comp_composite, Category.comp_id]⟩
  have h2 := h1.paste_horiz hL
  rw [Category.id_comp] at h2
  exact ⟨_, h2⟩

end HodgeAtoms

module

public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.blowup_pullback_last
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.resolution_base_change
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Functorial
import Hironaka.Resolution.Algebraic.Kol07.Thm36.LastIsoTransport

/-!
# The resolution followed by the principalization of an ideal commutes with smooth base change
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- If the triple `T'` is the pullback of the triple `T` along a smooth morphism `g`, then the
canonical principalization of `T'` is the base change of that of `T` along `g`. -/
theorem exists_isPullback_principalization_of_isPullbackOf (T T' : Triple ℂ)
    (g : T'.X.left ⟶ T.X.left) [Smooth g] (h : T'.IsPullbackOf T g) :
    ∃ L : (Hironaka.Sequence.BP T').last ⟶ (Hironaka.Sequence.BP T).last,
      IsPullback L (Hironaka.Sequence.BP T').composite (Hironaka.Sequence.BP T).composite g := by
  have e := Hironaka.Sequence.BP_pullback_eraseEmpty T T' g h
  obtain ⟨L, hL⟩ := blowUpSequence_exists_isPullback_last (Hironaka.Sequence.BP T) g _ rfl
  revert e
  generalize Hironaka.Sequence.BP T' = S
  rintro rfl
  set P := (Hironaka.Sequence.BP T).pullback g
  have h1 : IsPullback (Hironaka.Sequence.eraseEmptyLastIso P).hom P.eraseEmpty.composite
      P.composite (𝟙 _) :=
    IsPullback.of_horiz_isIso
      ⟨by rw [Hironaka.Sequence.eraseEmptyLastIso_hom_comp_composite, Category.comp_id]⟩
  have h2 := h1.paste_horiz hL
  rw [Category.id_comp] at h2
  exact ⟨_, h2⟩

/-- Let `g : Y ⟶ X` be a smooth morphism of integral complex varieties and `J` an ideal on `X`. The
functorial resolution of `Y` followed by the canonical principalization of the pullback of `J` is
the base change along `g` of the functorial resolution of `X` followed by the canonical
principalization of the pullback of `J`. -/
theorem exists_isPullback_resolution_principalization {X Y : Scheme} [X.Over 𝐒] [Y.Over 𝐒]
    [LocallyOfFiniteType (X ↘ 𝐒)] [QuasiCompact (X ↘ 𝐒)] [IsSeparated (X ↘ 𝐒)]
    [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType (Y ↘ 𝐒)] [QuasiCompact (Y ↘ 𝐒)] [IsSeparated (Y ↘ 𝐒)]
    [AlgebraicGeometry.IsIntegral Y] (g : Y ⟶ X) [g.IsOver 𝐒] [Smooth g] (J : X.IdealSheafData)
    (T T' : Triple ℂ)
    (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X).last)
    (he : e.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒) = T.X.hom)
    (hE : T.E = .empty _)
    (hI : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite).comap e.hom)
    (e' : T'.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last)
    (he' : e'.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ≫ (Y ↘ 𝐒) = T'.X.hom)
    (hE' : T'.E = .empty _)
    (hI' : T'.I =
      ((J.comap g).comap ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite).comap e'.hom) :
    ∃ L : (Hironaka.Sequence.BP T').last ⟶ (Hironaka.Sequence.BP T).last,
      IsPullback L
        (((Hironaka.Sequence.BP T').composite ≫ e'.hom) ≫
          ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite)
        (((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
          ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite) g := by
  obtain ⟨L₀, h₀⟩ := functorialResolution_exists_isPullback (X := X) (Y := Y) g
  revert h₀ L₀
  revert he hI he' hI'
  revert e e'
  generalize (Hironaka.Resolution.BRFunctor ℂ).seq X = SX
  generalize (Hironaka.Resolution.BRFunctor ℂ).seq Y = SY
  intro e e' he hI he' hI' L₀ h₀
  have : Smooth L₀ := MorphismProperty.of_isPullback h₀.flip ‹Smooth g›
  let gT : T'.X.left ⟶ T.X.left := e'.hom ≫ L₀ ≫ e.inv
  have hgT : Smooth gT := by
    dsimp only [gT]
    infer_instance
  have hgTe : gT ≫ e.hom = e'.hom ≫ L₀ := by
    simp only [gT, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hgTX : gT ≫ e.hom ≫ SX.composite = e'.hom ≫ SY.composite ≫ g := by
    rw [← Category.assoc, hgTe, Category.assoc, h₀.w]
  have hpb : T'.IsPullbackOf T gT := by
    refine ⟨?_, ?_, ?_⟩
    · change gT ≫ T.X.hom = T'.X.hom
      rw [← he, ← he']
      have h1 : g ≫ (X ↘ 𝐒) = Y ↘ 𝐒 := comp_over g 𝐒
      rw [← h1, ← Category.assoc e.hom, ← Category.assoc gT, hgTX]
      simp only [Category.assoc]
    · rw [hI, hI', ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        Category.assoc, hgTX]
    · rw [hE, hE']
      exact congrArg (fun c : PEmpty → T'.X.left.IdealSheafData =>
        ({ ι := PEmpty, component := c } : T'.X.left.DivisorFamily)) (funext fun i => i.elim)
  obtain ⟨L, hL⟩ := exists_isPullback_principalization_of_isPullbackOf T T' gT hpb
  have h2 : IsPullback gT e'.hom e.hom L₀ := IsPullback.of_vert_isIso ⟨hgTe⟩
  exact ⟨L, (hL.paste_vert h2).paste_vert h₀⟩

end HodgeAtoms

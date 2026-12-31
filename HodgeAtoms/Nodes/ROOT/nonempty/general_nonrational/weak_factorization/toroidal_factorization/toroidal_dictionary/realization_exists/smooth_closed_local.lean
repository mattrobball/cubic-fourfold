module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms
import Hironaka.Resolution.Algebraic.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Smoothness of a reduced closed subscheme from smooth local models
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HodgeAtoms

/-- Let `b : V ⟶ Y` be a smooth morphism over `S` and `T` a closed subset of `Y` whose reduced
subscheme is smooth over `S`. The reduced subscheme on the preimage of `T` is smooth over `S`. -/
private theorem smooth_vanishingIdeal_preimage {V Y S : Scheme.{0}} [NoetherianSpace Y] (b : V ⟶ Y)
    [Smooth b] (t : Y ⟶ S) (T : Closeds Y)
    (hT : Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ t)) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal (T.preimage b.continuous)).subschemeι ≫ b ≫ t) := by
  rw [← Hironaka.Smooth.comap_vanishingIdeal_of_smooth b T]
  have h1 := (Scheme.IdealSheafData.vanishingIdeal T).isPullback_comap_subschemeι b
  have h2 := MorphismProperty.of_isPullback (P := @Smooth) h1 inferInstance
  have h3 := MorphismProperty.comp_mem @Smooth _ _ h2 hT
  rwa [← Category.assoc, ← h1.w, Category.assoc] at h3

/-- Let `Z` be a closed subset of a scheme `X` over `S`. If every point of `Z` has an open
neighbourhood with a smooth morphism over `S` to a scheme `Y`, for which `Z` is the preimage of a
closed subset of `Y` with smooth reduced subscheme, then the reduced subscheme on `Z` is smooth
over `S`. -/
theorem smooth_vanishingIdeal_of_local {X S : Scheme.{0}} (s : X ⟶ S) (Z : Closeds X)
    (h : ∀ z ∈ Z, ∃ (V : X.Opens) (_ : z ∈ V) (Y : Scheme.{0}) (_ : NoetherianSpace Y) (t : Y ⟶ S)
      (b : V.toScheme ⟶ Y) (_ : Smooth b) (T : Closeds Y), b ≫ t = V.ι ≫ s ∧
        (∀ x : V.toScheme, b x ∈ T ↔ V.ι x ∈ Z) ∧
        Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ t)) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ s) := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hmem (w : I.subscheme) : I.subschemeι w ∈ Z := by
    have h1 : I.subschemeι w ∈ (I.support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨w, rfl⟩
    rwa [Hironaka.Sequence.support_vanishingIdeal_eq] at h1
  choose V hV Y hY t b hb T hbt hT hs using fun w : I.subscheme => h _ (hmem w)
  let m (w : I.subscheme) := Scheme.IdealSheafData.subschemeMap (I.comap (V w).ι) I (V w).ι
    (I.le_map_comap (V w).ι)
  have hsq (w : I.subscheme) : IsPullback (I.comap (V w).ι).subschemeι (m w) (V w).ι I.subschemeι :=
    I.isPullback_comap_subschemeι (V w).ι
  have hm (w : I.subscheme) : IsOpenImmersion (m w) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hsq w) inferInstance
  have hcov (w : I.subscheme) : ∃ j y, m j y = w := by
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (hsq w) ⟨I.subschemeι w, hV w⟩ w rfl
    exact ⟨w, y, hy⟩
  let 𝒰 : I.subscheme.OpenCover := Scheme.Cover.mkOfCovers I.subscheme _ m hcov hm
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0}) 𝒰).2 fun w => ?_
  change Smooth (m w ≫ I.subschemeι ≫ s)
  have h1 : (T w).preimage (b w).continuous = Z.preimage (V w).ι.continuous :=
    SetLike.ext fun x => hT w x
  have := hY w
  have := hb w
  have h2 := smooth_vanishingIdeal_preimage (b w) (t w) (T w) (hs w)
  rw [h1, hbt w, ← Hironaka.Sequence.vanishingIdeal_comap_of_isOpenImmersion] at h2
  rw [← Category.assoc, ← (hsq w).w, Category.assoc]
  exact h2

end HodgeAtoms

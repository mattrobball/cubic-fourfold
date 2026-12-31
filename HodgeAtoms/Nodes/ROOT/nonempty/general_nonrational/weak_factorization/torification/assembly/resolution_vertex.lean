module

public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.resolution_principalization
import Hironaka.Scheme.BlowUpSequence.Projective

/-!
# The functorial resolution of a complete complex variety
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A morphism of complex varieties that is an isomorphism over a nonempty open set is
birational. -/
theorem exists_partialIso_of_nonempty {Z X : Scheme} [IsIntegral Z] [IsIntegral X] (z : Z ⟶ 𝐒)
    (x : X ⟶ 𝐒) (f : Z ⟶ X) (hf : f ≫ x = z) (O : X.Opens) (hO : (O : Set X).Nonempty)
    (hiso : IsIso (f ∣_ O)) :
    ∃ i : Z.PartialIso X, i.IsOver z x ∧ f.toRationalMap = i.toRationalMap := by
  have hne : ((f ⁻¹ᵁ O : Z.Opens) : Set Z).Nonempty := by
    obtain ⟨y, hy⟩ := hO
    exact ⟨((inv (f ∣_ O)) ⟨y, hy⟩).1, ((inv (f ∣_ O)) ⟨y, hy⟩).2⟩
  have h₁ : IsReduced (Over.mk z).left := inferInstanceAs (IsReduced Z)
  let F : Over.mk z ⟶ Over.mk x := Over.homMk f hf
  have h₂ : IsIso (F.left ∣_ O) := hiso
  exact exists_partialIso_of_isIso_restrict F O (O.isOpen.dense hO) ((f ⁻¹ᵁ O).isOpen.dense hne)

/-- The functorial resolution of a complete complex variety `X` is a complete nonsingular variety,
projective and birational over `X`, and its morphism to `X` is an isomorphism over the smooth locus;
if `X` is nonsingular, then it is an isomorphism. -/
theorem functorialResolution_complete (X : Scheme) [X.Over 𝐒] [IsIntegral X] [IsProper (X ↘ 𝐒)] :
    let c := ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite
    IsIntegral ((Hironaka.Resolution.BRFunctor ℂ).seq X).last ∧ IsProper (c ≫ (X ↘ 𝐒)) ∧
      Smooth (c ≫ (X ↘ 𝐒)) ∧ IsGrothendieckProjective c ∧
      (∃ i : Scheme.PartialIso ((Hironaka.Resolution.BRFunctor ℂ).seq X).last X,
        i.IsOver (c ≫ (X ↘ 𝐒)) (X ↘ 𝐒) ∧ c.toRationalMap = i.toRationalMap) ∧
      IsIso (c ∣_ (X ↘ 𝐒).smoothLocus) ∧ (Smooth (X ↘ 𝐒) → IsIso c) := by
  intro c
  obtain ⟨h1, h2, h3, h4⟩ := functorialResolution_properties (X := X)
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (X ↘ 𝐒)
  have : AlgebraicGeometry.IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ 𝐒) }
  have hη : genericPoint X ∈ (X ↘ 𝐒).smoothLocus :=
    (X ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  refine ⟨h1, inferInstance, h3, Scheme.BlowUpSequence.isProjective_composite _,
    exists_partialIso_of_nonempty _ _ c rfl _ ⟨_, hη⟩ h4, h4, fun hX => ?_⟩
  have h5 : IsIso (c ∣_ (⊤ : X.Opens)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff.mpr hX]
    exact h4
  have ht : ∀ Y : Scheme, IsIso (⊤ : Y.Opens).ι := fun Y => by
    rw [← Scheme.topIso_hom]
    infer_instance
  have h6 : IsIso ((c ⁻¹ᵁ (⊤ : X.Opens)).ι ≫ c) := by
    rw [← morphismRestrict_ι]
    have := ht X
    infer_instance
  have h7 : IsIso (c ⁻¹ᵁ (⊤ : X.Opens)).ι := by
    rw [Scheme.Hom.preimage_top]
    exact ht _
  exact IsIso.of_isIso_comp_left (c ⁻¹ᵁ (⊤ : X.Opens)).ι c

end HodgeAtoms

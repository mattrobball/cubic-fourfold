module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

/-!
# Scheme-level universal property of relative Kähler differentials

This definition states the global existence and universal property for every
scheme over `Spec ℂ`. It uses the existing category of module sheaves and the
existing relative derivations. Proving this proposition, and hence constructing
the representing module sheaf and its derivation, remains an obligation.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- A section of the base scheme pulled back to `Y` is the image of a complex scalar.
This includes the empty base open, whose sections pull back to the zero ring. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials.base_section_scalar_image"]
theorem kahler_base_section_scalar_image (Y : Scheme)
    (f : Y ⟶ Spec (CommRingCat.of ℂ))
    (U : (Spec (CommRingCat.of ℂ)).Opens) (a : Γ(Spec (CommRingCat.of ℂ), U)) :
    ∃ z : ℂ, f.app U a =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        f.appLE ⊤ (f ⁻¹ᵁ U) (by simp)) z := by
  classical
  have : Subsingleton (Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  by_cases h : Nonempty U
  · have hU : U = ⊤ := by
      apply TopologicalSpace.Opens.ext
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨u⟩ := h
      exact (Subsingleton.elim u.val x) ▸ u.property
    subst U
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom a, ?_⟩
    rw [Scheme.Hom.appLE_eq_app]
    change f.app ⊤ a = f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom a))
    rw [Iso.hom_inv_id_apply]
  · have hU : U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      ext x
      exact ⟨fun hx ↦ (h ⟨⟨x, hx⟩⟩).elim, fun hx ↦ hx.elim⟩
    subst U
    have : Subsingleton Γ(Spec (CommRingCat.of ℂ), ⊥) :=
      CommRingCat.subsingleton_of_isTerminal
        ((Spec (CommRingCat.of ℂ)).sheaf.isTerminalOfEqEmpty rfl)
    have ha : a = 0 := Subsingleton.elim _ _
    refine ⟨0, ?_⟩
    change (f.app ⊥).hom a = _
    rw [ha, map_zero]
    change 0 = (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      f.appLE ⊤ (f ⁻¹ᵁ ⊥) (by simp)).hom) 0
    rw [map_zero]

/-- The sheaf of relative Kähler differentials `Ω_{Y/R}` of a scheme `Y` over `Spec R`, with
structure morphism `f`, together with its universal `R`-derivation: the library pair
`Scheme.relativeDifferentials R Y` and `Scheme.universalDerivation R Y` for the over-structure
given by `f`. Its universal property is `Scheme.relativeDifferentialsHomEquiv`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials"]
noncomputable def kahler_differentials {R : Type u} [CommRing R] (Y : Scheme.{u})
    (f : Y ⟶ Spec (CommRingCat.of R)) :
    letI : Y.Over (Spec (CommRingCat.of R)) := ⟨f⟩
    Σ Ω : Y.Modules, Ω.Derivation R :=
  letI : Y.Over (Spec (CommRingCat.of R)) := ⟨f⟩
  ⟨Y.relativeDifferentials R, Y.universalDerivation R⟩


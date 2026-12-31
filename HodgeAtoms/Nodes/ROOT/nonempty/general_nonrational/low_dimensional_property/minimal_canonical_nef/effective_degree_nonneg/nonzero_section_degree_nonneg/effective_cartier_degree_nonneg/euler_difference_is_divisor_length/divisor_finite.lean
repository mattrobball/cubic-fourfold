module

public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.divisor_finite"]
theorem divisor_finite
    (X : Scheme) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim X ≤ 1)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    IsFinite (I.subschemeι ≫ (X ↘ Spec (.of ℂ))) ∧
      IsAffine I.subscheme ∧
      (letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
        (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (I.subschemeι ≫ (X ↘ Spec (.of ℂ))).appTop).hom).toAlgebra
       FiniteDimensional ℂ Γ(I.subscheme, ⊤)) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have hdisc : DiscreteTopology I.subscheme := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    obtain ⟨U, hxU, g, hg, hgen⟩ := hI x.1
    have hdimU : ringKrullDim Γ(X, U) ≤ 1 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
      rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
      exact (topologicalKrullDim_subspace_le X U).trans hdim
    -- A regular local equation drops dimension by at least one.
    have hdimQ : ringKrullDim (Γ(X, U) ⧸ I.ideal U) ≤ 0 := by
      rw [hgen]
      apply ENat.WithBot.add_le_add_one_right_iff.mp
      simpa using (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hg).trans hdimU
    have : IsNoetherianRing Γ(X, U) :=
      IsLocallyNoetherian.component_noetherian U
    have : Ring.KrullDimLE 0 (Γ(X, U) ⧸ I.ideal U) := Ring.krullDimLE_iff.mpr hdimQ
    have : IsArtinianRing (Γ(X, U) ⧸ I.ideal U) :=
      isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
    have : IsOpenImmersion (I.subschemeCover.f U) :=
      I.subschemeCover.openCover.map_prop U
    have : DiscreteTopology (Spec (I.subschemeCover.X U)) :=
      inferInstanceAs (DiscreteTopology (PrimeSpectrum (Γ(X, U) ⧸ I.ideal U)))
    have hxrange : x ∈ (I.subschemeCover.f U).opensRange := by
      rw [I.opensRange_subschemeCover_map]
      exact hxU
    obtain ⟨y, hy⟩ := hxrange
    have hopen := (I.subschemeCover.f U).isOpenEmbedding.isOpenMap
      ({y} : Set (Spec (I.subschemeCover.X U))) (isOpen_discrete _)
    simpa [hy] using hopen
  -- The zero-dimensional Cartier charts are discrete, so the structure morphism is quasi-finite.
  have hf : LocallyQuasiFinite (I.subschemeι ≫ (X ↘ Spec (.of ℂ))) :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
      isDiscrete_iff_discreteTopology.mpr inferInstance
  have hfinite : IsFinite (I.subschemeι ≫ (X ↘ Spec (.of ℂ))) :=
    IsFinite.of_locallyQuasiFinite _
  let := hfinite
  refine ⟨hfinite, isAffine_of_isAffineHom (I.subschemeι ≫ (X ↘ Spec (.of ℂ))), ?_⟩
  change RingHom.Finite
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (I.subschemeι ≫ (X ↘ Spec (.of ℂ))).appTop).hom)
  exact RingHom.Finite.comp
    (Scheme.Hom.finite_appTop (I.subschemeι ≫ (X ↘ Spec (.of ℂ))))
    (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective)

end HodgeAtoms

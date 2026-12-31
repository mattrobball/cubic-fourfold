module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The rank of a finite flat morphism of schemes is unchanged under generization: if `y'`
specializes to `y`, the ranks at `y'` and at `y` agree. -/
@[blueprint "finite_flat_rank_generization"]
theorem finite_flat_rank_eq_of_specializes {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f]
    {y' y : Y} (h : y' ⤳ y) : f.finrank y' = f.finrank y := by
  obtain ⟨R, ι, _, p, rfl⟩ := Y.exists_Spec_apply_eq y
  obtain ⟨q, rfl⟩ : y' ∈ Set.range ι := h.mem_open ι.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
  have hqp : q ⤳ p := ι.isOpenEmbedding.toIsInducing.specializes_iff.mp h
  rw [← Scheme.Hom.finrank_pullback_snd f ι q, ← Scheme.Hom.finrank_pullback_snd f ι p]
  -- The rank over an affine base is the rank of a finite flat ring map at a prime.
  have key : ∀ {Z : Scheme.{u}} (f' : Z ⟶ Spec R) [IsFinite f'] [Flat f'] {q p : Spec R},
      q ⤳ p → f'.finrank q = f'.finrank p := by
    intro Z f' _ _ q p hqp
    have : IsAffine Z := isAffine_of_isAffineHom f'
    rw [← Scheme.Hom.finrank_comp_left_of_isIso Z.isoSpec.inv f']
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ f')
    have h1 : IsFinite (Spec.map φ) := hφ ▸ inferInstance
    have h2 : Flat (Spec.map φ) := hφ ▸ inferInstance
    rw [← hφ]
    simp only [IsFinite.SpecMap_iff, Flat.SpecMap_iff] at h1 h2
    rw [Scheme.Hom.finrank_SpecMap_eq_finrank h1 h2]
    algebraize [φ.hom]
    rw [← RingHom.algebraMap_toAlgebra φ.hom, RingHom.finrank_algebraMap]
    exact Module.rankAtStalk_eq_of_le_of_finite_of_flat _
      ((PrimeSpectrum.le_iff_specializes _ _).mpr hqp)
  exact key _ hqp

end HodgeAtoms

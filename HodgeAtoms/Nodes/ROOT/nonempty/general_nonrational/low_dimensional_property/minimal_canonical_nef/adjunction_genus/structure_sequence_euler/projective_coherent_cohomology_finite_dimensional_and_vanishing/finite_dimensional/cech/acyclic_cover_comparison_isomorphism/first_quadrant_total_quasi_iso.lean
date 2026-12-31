module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.first_quadrant_upNat_has_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.first_quadrant_upNat_total_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.first_quadrant_total_quasi_iso_nat_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.quasiIso_restriction_upNat_of_zero_negative
import HodgeAtoms.Blueprint.Attr
import TauCeti.Algebra.Homology.TotalComplex.MappingCone

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms

universe v u

/-- A map of integer-indexed first-quadrant bicomplexes in an abelian category that is a
quasi-isomorphism on every column `K.X p ⟶ L.X p` induces a quasi-isomorphism of total complexes. -/
@[blueprint "first_quadrant_total_quasi_iso"]
theorem quasiIso_total_map_of_firstQuadrant_columns
    {A : Type u} [Category.{v} A] [Abelian A]
    {K L : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
    (φ : K ⟶ L)
    (hK : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((K.X p).X q))
    (hL : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((L.X p).X q))
    (hφ : ∀ p, QuasiIso (φ.f p)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) := by
  have hfin : ∀ {M : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)},
      (∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((M.X p).X q)) →
      ∀ n : ℤ, {p : ℤ | ¬ IsZero ((M.X p).X (n - p))}.Finite := by
    intro M hM n
    refine (Set.finite_Icc 0 n).subset ?_
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    have hp0 : 0 ≤ p := by
      by_contra h0
      push_neg at h0
      exact hp (hM p (n - p) (Or.inl h0))
    have hpn : p ≤ n := by
      by_contra h1
      push_neg at h1
      exact hp (hM p (n - p) (Or.inr (by omega)))
    exact ⟨hp0, hpn⟩
  exact HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals φ (hfin hK) (hfin hL)
    (Or.inl hφ)
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.orbit_closure
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_algebra_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.monomial_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.subdivision_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_chart
import Hironaka.Scheme.BlowUpSequence.Remark33Exceptional

/-!
# The toric morphism of a star subdivision is a blow-up
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric TopologicalSpace

namespace HodgeAtoms

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The affine blow-up algebra of the unit ideal at the unit element is the ring itself. -/
private theorem exists_affineBlowUpAlgebra_top_ringEquiv (R : Type*) [CommRing R] :
    ∃ e : affineBlowUpAlgebra (⊤ : Ideal R) 1 ≃+* R, ∀ p, e (algebraMap R _ p) = p :=
  exists_affineBlowUpAlgebra_ringEquiv (RingHom.id R) Function.injective_id Submodule.mem_top
    (one_mem _) (by rw [Ideal.map_id, map_one, Ideal.span_singleton_one])
    fun x => ⟨0, x, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, by
      rw [pow_zero, mul_one]; rfl⟩

/-- For a ray of a regular cone there is a character in the dual semigroup which is one on the
primitive generator of this ray and zero on the primitive generators of the other rays. -/
private theorem exists_dual_character (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) (ρ₀ : ToricRay σ) : ∃ e : dualSemigroup hi σ,
      (e : N →+ ℤ) (primitiveGenerator hi hσ.toIsToricCone ρ₀) = 1 ∧
        ∀ ρ, ρ ≠ ρ₀ → (e : N →+ ℤ) (primitiveGenerator hi hσ.toIsToricCone ρ) = 0 := by
  classical
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  have hbρ (ρ : ToricRay σ) : b (Sum.inl ρ) = primitiveGenerator hi hσ.toIsToricCone ρ :=
    (hb ρ).eq_primitiveGenerator hi hσ.toIsToricCone
  have h (ρ : ToricRay σ) : (b.coord (Sum.inl ρ₀)).toAddMonoidHom
      (primitiveGenerator hi hσ.toIsToricCone ρ) = if ρ = ρ₀ then 1 else 0 := by
    rw [← hbρ]
    change b.repr (b (Sum.inl ρ)) (Sum.inl ρ₀) = _
    rw [b.repr_self, Finsupp.single_apply]
    exact if_congr Sum.inl_injective.eq_iff rfl rfl
  refine ⟨⟨(b.coord (Sum.inl ρ₀)).toAddMonoidHom,
    (mem_dualSemigroup_iff_of_isPrimitiveGenerator hi hσ.toIsToricCone
      (fun ρ => isPrimitiveGenerator_primitiveGenerator hi hσ.toIsToricCone ρ) _).2 fun ρ => ?_⟩,
    (h ρ₀).trans (ite_eq_left rfl), fun ρ hρ => (h ρ).trans (ite_eq_right hρ)⟩
  rw [h ρ]
  split_ifs
  exacts [zero_le_one, le_rfl]

/-- The toric morphism of the star subdivision of a regular fan along a nonzero cone `τ` is the
blow-up of the toric scheme along the reduced closed subscheme of `τ`. -/
theorem isBlowUp_starSubdivisionAlong (Φ : TauCeti.Toric.Fan i) (hΦ : Φ.IsRegular) (τ : Φ.cones)
    (hτ : τ.1 ≠ ⊥) :
    IsBlowUp (Scheme.IdealSheafData.vanishingIdeal (coneClosedSet Φ τ))
      (Φ.starSubdivisionAlong_isSubdivision hΦ τ.2 hτ).toFanHom.algebraicMap := by
  have hne : Nonempty (Φ.starSubdivisionAlong hΦ τ.2).cones := by
    obtain ⟨C, hC, -⟩ := (Φ.starSubdivisionAlong_isSubdivision hΦ τ.2 hτ).exists_mem_cone τ.2
      (zero_mem _)
    exact ⟨⟨C, hC⟩⟩
  refine isBlowUp_toFanHom_of_charts _ hne _ fun C₀ => ?_
  rcases (Fan.mem_starSubdivisionAlong_cones Φ hΦ τ.2).1 C₀.2 with ⟨hC, hle⟩ | ⟨σ, hσ, hle, hC⟩
  · -- A cone of the fan which does not contain `τ`.
    obtain ⟨e, he⟩ := exists_affineBlowUpAlgebra_top_ringEquiv (affineCoordinateRing Φ.lattice C₀.1)
    exact ⟨C₀, le_rfl, ⟨C₀.1, hC⟩, le_rfl, ⊤, ⟨1, Submodule.mem_top⟩, e,
      (comap_vanishingIdeal_coneClosedSet_of_not_le Φ (σ := ⟨C₀.1, hC⟩) hle).trans
        Remark33.specIdealSheaf_top.symm, fun m z => he _⟩
  · -- A cone of the star subdivision of a cone `σ` containing `τ`.
    have hreg : IsRegularCone i σ := Fan.isRegular_iff.1 hΦ _ hσ
    let A := ToricRay.faceFinset (Φ.isFaceOf_of_le hσ τ.2 hle) (Φ.isToricCone τ.2).fg
    obtain ⟨S, ⟨ρ₀, hρ₀, hS⟩, hSC⟩ := (Fan.mem_starSubdivision_cones Φ.lattice A hreg).1 hC
    obtain ⟨m₀, h1, h2⟩ := exists_dual_character Φ.lattice hreg ρ₀
    obtain ⟨e, he⟩ := starChartRingEquiv Φ.lattice hreg A ρ₀ hρ₀ m₀ h1 h2
    have hmem : starSubdivisionCone Φ.lattice A hreg.toIsToricCone {k | k ≠ some ρ₀} ∈
        (Φ.starSubdivisionAlong hΦ τ.2).cones :=
      (Fan.mem_starSubdivisionAlong_cones Φ hΦ τ.2).2 (Or.inr ⟨σ, hσ, hle,
        (Fan.mem_starSubdivision_cones Φ.lattice A hreg).2
          ⟨{k | k ≠ some ρ₀}, ⟨ρ₀, hρ₀, fun h => h rfl⟩, rfl⟩⟩)
    let J : Ideal (affineCoordinateRing Φ.lattice σ) := Ideal.span
      {y | ∃ m : dualSemigroup Φ.lattice σ,
        (∃ ρ ∈ A, 0 < (m : N →+ ℤ) (primitiveGenerator Φ.lattice hreg.toIsToricCone ρ)) ∧
          y = MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)}
    have ha : MonoidAlgebra.single (Multiplicative.ofAdd m₀) (1 : ℂ) ∈ J :=
      Ideal.subset_span ⟨m₀, ⟨ρ₀, hρ₀, by rw [h1]; exact zero_lt_one⟩, rfl⟩
    refine ⟨⟨_, hmem⟩, ?_, ⟨σ, hσ⟩, starSubdivisionCone_le Φ.lattice A hreg.toIsToricCone _, J,
      ⟨_, ha⟩, e.toRingEquiv, ?_, he⟩
    · rw [← hSC]
      exact starSubdivisionCone_mono _ _ _ fun k hk h => hS (h ▸ hk)
    · exact (comap_vanishingIdeal_coneClosedSet Φ hΦ (σ := ⟨σ, hσ⟩) hle).trans
        (congrArg specIdealSheaf (positiveMonomialIdeal_eq_span _ _ _))

end HodgeAtoms

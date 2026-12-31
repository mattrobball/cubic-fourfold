module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import TauCeti.AlgebraicTopology.Cohomology.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- For every integer `r ≥ 1`, the `r`-th cup power of the rational first Chern class
`h ∈ H²(ℂℙ^{r-1}; ℚ)` of the weight-one associated line bundle vanishes in the graded rational
singular cohomology cup-product algebra `H*(ℂℙ^{r-1}; ℚ)`. -/
@[blueprint "cp_hyperplane_pow_zero"]
theorem cpHyperplanePowZero (r : ℕ) (hr : 1 ≤ r) :
    let X : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
    let H : ℕ → Type := fun n ↦
      X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
    let c₁Z := integralLineFirstChernClass
      (TauCeti.ComplexProjectiveSpace (r - 1)) ℂ
      (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber
      (Module.finrank_self ℂ)
    let h : H 2 := (HodgeAtoms.integralCoefficientMap X 2).hom c₁Z
    (DirectSum.of H 2 h) ^ r = 0 := by
  intro X H c₁Z h
  have : ∀ V : ModuleCat.{0} ℚ, HasProjectiveDimensionLE V 1 := fun V ↦ by
    have : Module.Free ℚ V := Module.Free.of_divisionRing ℚ V
    have : Module.Projective ℚ V := Module.Projective.of_free
    have : Projective V := (IsProjective.iff_projective (R := ℚ) (P := V)).mp ‹_›
    infer_instance
  have hfin : Module.finrank ℝ (Fin (r - 1) → ℂ) = (r - 1) * 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Fin (r - 1) → ℂ)]
    simp [Complex.finrank_real_complex, mul_comm]
  have hzero : Limits.IsZero
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (r • 2)) :=
    TauCeti.isZero_singularCohomology_of_compactSpace (k := ℚ)
      (M := TauCeti.ComplexProjectiveSpace (r - 1)) (E := Fin (r - 1) → ℂ)
      (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) hfin (by simp only [smul_eq_mul]; omega)
  have : Subsingleton (H (r • 2)) := ModuleCat.subsingleton_of_isZero hzero
  rw [DirectSum.ofPow, Subsingleton.elim (GradedMonoid.GMonoid.gnpow r h) 0, map_zero]

end HodgeAtoms

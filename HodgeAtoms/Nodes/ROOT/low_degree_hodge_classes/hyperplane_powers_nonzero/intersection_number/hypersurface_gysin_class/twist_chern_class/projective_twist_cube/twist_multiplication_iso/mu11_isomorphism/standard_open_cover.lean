module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

public section

open AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard opens `D₊(xᵢ)` of the six degree-one variables cover
`Proj ℂ[x₀,…,x₅]` with its total-degree grading. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover"]
theorem proj_mvPolynomial_iSup_basicOpen_X_eq_top :
    ⨆ i : Fin 6, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (MvPolynomial.X i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro p hp
  have h0 : GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 0 p = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
  have hc : p.coeff 0 = 0 := by
    have := congrArg (fun q : MvPolynomial _ _ => q.coeff 0) h0
    rw [GradedRing.proj_apply] at this
    erw [MvPolynomial.decomposition.decompose'_apply,
      MvPolynomial.coeff_homogeneousComponent] at this
    simpa using this
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨i, Set.mem_univ _, hi⟩

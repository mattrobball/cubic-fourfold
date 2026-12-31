module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry ComplexProjectiveSpace

namespace HodgeAtoms

/-- The three standard coordinate sections of the projective line over the complex point have pairwise disjoint images. -/
@[blueprint "standard_three_point_projective_line_sections_disjoint"]
theorem standardThreePointProjectiveLine_sectionsDisjoint :
    let S := Spec (CommRingCat.of ℂ)
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    Pairwise (fun i j => Disjoint (Set.range (marks i)) (Set.range (marks j))) := by
  classical
  dsimp only
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hx₁ with ⟨p, hp⟩
  rcases hx₂ with ⟨q, hq⟩
  have hpq : p = q := Subsingleton.elim _ _
  subst q
  let coords : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
  have hvi : coords i ≠ 0 := by
    fin_cases i <;> norm_num [coords]
  have hvj : coords j ≠ 0 := by
    fin_cases j <;> norm_num [coords]
  have hcoord : ∃ k : Fin 2,
      (coords i k = 0 ∧ coords j k ≠ 0) ∨
      (coords i k ≠ 0 ∧ coords j k = 0) := by
    fin_cases i <;> fin_cases j <;> simp_all [coords]
  letI : GradedAlgebra (ComplexProjectiveSpace.UniversalGrading 1) :=
    MvPolynomial.gradedAlgebra
  let pr : ProjectiveSpace (Fin 2) (Spec ↧ℂ) ⟶
      Proj (ComplexProjectiveSpace.UniversalGrading 1) := Limits.pullback.snd
    (Limits.terminal.from (Spec ↧ℂ))
    (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading 1)))
  have hproj :
      (ComplexProjectiveSpace.chartIntegralProj (coords i) hvi) p =
        (ComplexProjectiveSpace.chartIntegralProj (coords j) hvj) p := by
    have h' := congrArg (fun y => pr y) (hp.trans hq.symm)
    change
      ((ComplexProjectiveSpace.vectorToProjectiveSpace (coords i) hvi ≫ pr) p) =
        ((ComplexProjectiveSpace.vectorToProjectiveSpace (coords j) hvj ≫ pr) p) at h'
    rw [ComplexProjectiveSpace.vectorToProjectiveSpace_toProj,
      ComplexProjectiveSpace.vectorToProjectiveSpace_toProj] at h'
    exact h'
  rcases hcoord with ⟨k, hcases⟩
  rcases hcases with ⟨hzero, hnonzero⟩ | ⟨hnonzero, hzero⟩
  · have hmem : (ComplexProjectiveSpace.chartIntegralProj (coords j) hvj) p ∈
        Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
      have hpre : p ∈ (ComplexProjectiveSpace.chartIntegralProj (coords j) hvj) ⁻¹ᵁ
          Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
        rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen (coords j) hvj _
          zero_lt_one (MvPolynomial.isHomogeneous_X _ k)]
        simp [hnonzero]
      simpa using hpre
    have hnotmem : (ComplexProjectiveSpace.chartIntegralProj (coords i) hvi) p ∉
        Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
      have hpre : p ∉ (ComplexProjectiveSpace.chartIntegralProj (coords i) hvi) ⁻¹ᵁ
          Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
        rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen (coords i) hvi _
          zero_lt_one (MvPolynomial.isHomogeneous_X _ k)]
        simp [hzero]
      simpa using hpre
    exact hnotmem (hproj ▸ hmem)
  · have hmem : (ComplexProjectiveSpace.chartIntegralProj (coords i) hvi) p ∈
        Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
      have hpre : p ∈ (ComplexProjectiveSpace.chartIntegralProj (coords i) hvi) ⁻¹ᵁ
          Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
        rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen (coords i) hvi _
          zero_lt_one (MvPolynomial.isHomogeneous_X _ k)]
        simp [hnonzero]
      simpa using hpre
    have hnotmem : (ComplexProjectiveSpace.chartIntegralProj (coords j) hvj) p ∉
        Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
      have hpre : p ∉ (ComplexProjectiveSpace.chartIntegralProj (coords j) hvj) ⁻¹ᵁ
          Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 1) (MvPolynomial.X k) := by
        rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen (coords j) hvj _
          zero_lt_one (MvPolynomial.isHomogeneous_X _ k)]
        simp [hzero]
      simpa using hpre
    exact hnotmem (hproj ▸ hmem)

end HodgeAtoms

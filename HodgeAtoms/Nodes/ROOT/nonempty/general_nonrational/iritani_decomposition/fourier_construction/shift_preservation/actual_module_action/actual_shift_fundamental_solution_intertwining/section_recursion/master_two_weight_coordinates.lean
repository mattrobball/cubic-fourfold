module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Two coordinate vectors defining the same complex point of projective space are
proportional by a nonzero scalar. -/
theorem masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq {n : ℕ}
    {v w : CoordinateSpace n} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : vectorToComplexPoint v hv = vectorToComplexPoint w hw) :
    ∃ c : ℂ, c ≠ 0 ∧ w = c • v := by
  obtain ⟨e, he⟩ := projectiveLineCoordinateHomeomorph n
  have hmk : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := by
    apply e.injective
    rw [he, he, projectivizationToComplexPoint_mk, projectivizationToComplexPoint_mk]
    exact h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v w hv hw).mp hmk
  refine ⟨((a⁻¹ : ℂˣ) : ℂ), Units.ne_zero _, ?_⟩
  have h2 := congrArg (fun y => (a⁻¹ : ℂˣ) • y) ha
  simpa [Units.smul_def] using h2

/-- Every complex point of projective space is defined by a nonzero coordinate vector. -/
theorem masterTwoWeight_exists_lift {n : ℕ}
    (p : ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) S))) :
    ∃ (v : CoordinateSpace n) (hv : v ≠ 0), vectorToComplexPoint v hv = p := by
  obtain ⟨x, hx⟩ := surjective_vectorToComplexPoint p
  exact ⟨x.1, x.2, hx⟩

/-- Transfer of homogeneous coordinates along a morphism of projective space acting on
coordinates by a matrix: if the matrix only mixes coordinates of the same weight (in the
sense that a source weight `b j` entering a target coordinate `i` with `b' i` forces
`b j = b' i`), then the transformed coordinates satisfy the weighted equivariance for `b'`. -/
theorem masterTwoWeight_transfer {Y : Over S}
    [MulAction ℂˣ (ComplexPoint Y)] {d : ℕ}
    (emb0 : Y ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S))
    (lin : Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S) ⟶
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S))
    (M : Fin (d + 1) → Fin (d + 1) → ℂ)
    (hMne : ∀ v : CoordinateSpace d, v ≠ 0 →
      (fun i => ∑ j, M i j * v j) ≠ 0)
    (hlin : ∀ (v : CoordinateSpace d) (hv : v ≠ 0),
      Point.map lin (vectorToComplexPoint v hv) =
        vectorToComplexPoint (fun i => ∑ j, M i j * v j) (hMne v hv))
    (u0 : ComplexPoint Y → CoordinateSpace d) (hu0 : ∀ z, u0 z ≠ 0)
    (hemb0 : ∀ z, Point.map emb0 z = vectorToComplexPoint (u0 z) (hu0 z))
    (b b' : Fin (d + 1) → ℤ)
    (hcompat : ∀ i j, M i j ≠ 0 → b j = b' i)
    (hequiv : ∀ (t : ℂˣ) (z : ComplexPoint Y), ∃ a : ℂˣ, ∀ j,
      u0 (t • z) j = (a : ℂ) * ((t ^ b j : ℂˣ) : ℂ) * u0 z j) :
    (∀ z, Point.map (emb0 ≫ lin) z =
      vectorToComplexPoint (fun i => ∑ j, M i j * u0 z j) (hMne _ (hu0 z))) ∧
    (∀ (t : ℂˣ) (z : ComplexPoint Y), ∃ a : ℂˣ, ∀ i,
      (∑ j, M i j * u0 (t • z) j) =
        (a : ℂ) * ((t ^ b' i : ℂˣ) : ℂ) * (∑ j, M i j * u0 z j)) := by
  refine ⟨fun z => ?_, fun t z => ?_⟩
  · have hcomp : Point.map (emb0 ≫ lin) z = Point.map lin (Point.map emb0 z) := by
      simp only [Point.map, Category.assoc]
    rw [hcomp, hemb0 z]
    exact hlin _ _
  · obtain ⟨a, ha⟩ := hequiv t z
    refine ⟨a, fun i => ?_⟩
    have hterm : ∀ j : Fin (d + 1),
        M i j * u0 (t • z) j =
          (a : ℂ) * ((t ^ b' i : ℂˣ) : ℂ) * (M i j * u0 z j) := by
      intro j
      rw [ha j]
      by_cases hM : M i j = 0
      · simp [hM]
      · rw [hcompat i j hM]
        ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]

end HodgeAtoms

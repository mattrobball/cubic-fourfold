module

public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
public import Mathlib.Algebra.DirectSum.Algebra
import all HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion

public noncomputable section

namespace HodgeAtoms.totalDegreeNovikovCompletion

variable {K R M : Type*} [CommRing K] [CommRing R] [Algebra K R] [AddCommMonoid M]
variable (energy : M →+ ℝ) (grading : ℤ → Submodule K R) (curveDegree : M →+ ℤ)
variable [SetLike.GradedMonoid grading]

/-- Over commutative coefficients the degreewise completion is a commutative ring. -/
@[expose] instance instCommRing : CommRing (totalDegreeNovikovCompletion energy grading curveDegree) :=
  { totalDegreeNovikovCompletionRing energy grading curveDegree with
    mul_comm := fun a b => by
      let := DirectSum.commRing (A := fun d => totalDegreeNovikovPiece energy grading curveDegree d)
      exact mul_comm (G := DirectSum ℤ fun d => totalDegreeNovikovPiece energy grading curveDegree d) a b }

/-- The degreewise completion is an algebra over the base ring. -/
@[no_expose] instance instAlgebra : Algebra K (totalDegreeNovikovCompletion energy grading curveDegree) :=
  inferInstanceAs (Algebra K (DirectSum ℤ fun d => totalDegreeNovikovPiece energy grading curveDegree d))

/-- The homogeneous elements of total degree `w`. -/
@[no_expose] def homogeneous (w : ℤ) : totalDegreeNovikovPiece energy grading curveDegree w →ₗ[K]
    totalDegreeNovikovCompletion energy grading curveDegree :=
  DirectSum.lof K ℤ (fun d => ↥(totalDegreeNovikovPiece energy grading curveDegree d)) w

/-- The coefficient at the exponent `q` of the component of total degree `w`. -/
@[no_expose] def coefficient (w : ℤ) (q : M) :
    totalDegreeNovikovCompletion energy grading curveDegree →+ R where
  toFun f := (DirectSum.component K ℤ
    (fun d => ↥(totalDegreeNovikovPiece energy grading curveDegree d)) w f).1.coeff q
  map_zero' := rfl
  map_add' _ _ := rfl

variable {energy grading curveDegree}

/-- Coefficients of a homogeneous element. -/
theorem coefficient_homogeneous (w w' : ℤ) (q : M)
    (f : totalDegreeNovikovPiece energy grading curveDegree w') :
    coefficient energy grading curveDegree w q (homogeneous energy grading curveDegree w' f) =
      if w' = w then f.1.coeff q else 0 := by
  change (DirectSum.of (fun d => ↥(totalDegreeNovikovPiece energy grading curveDegree d)) w' f w).1.coeff q = _
  split_ifs with h
  · subst h
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    rfl

/-- Homogeneous elements multiply as Novikov series. -/
theorem homogeneous_mul {i j : ℤ} (f : totalDegreeNovikovPiece energy grading curveDegree i)
    (g : totalDegreeNovikovPiece energy grading curveDegree j) :
    homogeneous energy grading curveDegree i f * homogeneous energy grading curveDegree j g =
      homogeneous energy grading curveDegree (i + j)
        ⟨f.1 * g.1, SetLike.mul_mem_graded f.2 g.2⟩ := by
  have h := DirectSum.of_mul_of
    (A := fun d : ℤ => ↥(totalDegreeNovikovPiece energy grading curveDegree d)) (i := i) (j := j) f g
  exact h

/-- The unit is the constant series in degree zero. -/
theorem homogeneous_one :
    homogeneous energy grading curveDegree 0
      ⟨1, SetLike.one_mem_graded (totalDegreeNovikovPiece energy grading curveDegree)⟩ = 1 := by
  rfl

omit [SetLike.GradedMonoid grading] in
/-- Equal series in equal degrees give equal homogeneous elements. -/
theorem homogeneous_congr [SetLike.GradedMonoid grading] {i j : ℤ} (h : i = j)
    (f : totalDegreeNovikovPiece energy grading curveDegree i)
    (g : totalDegreeNovikovPiece energy grading curveDegree j) (hfg : f.1 = g.1) :
    homogeneous energy grading curveDegree i f = homogeneous energy grading curveDegree j g := by
  subst h
  rw [Subtype.ext hfg]

/-- Every element is a finite sum of homogeneous elements. -/
theorem induction_homogeneous {p : totalDegreeNovikovCompletion energy grading curveDegree → Prop}
    (zero : p 0) (hom : ∀ w f, p (homogeneous energy grading curveDegree w f))
    (add : ∀ f g, p f → p g → p (f + g)) (f : totalDegreeNovikovCompletion energy grading curveDegree) :
    p f :=
  DirectSum.induction_on (motive := p) f zero hom add

end HodgeAtoms.totalDegreeNovikovCompletion

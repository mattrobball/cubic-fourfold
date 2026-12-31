module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.DirectSum.Internal

public noncomputable section

open scoped DirectSum

namespace HodgeAtoms

/-- The degree-`d` submodule of `TauCeti.NovikovSeries`, with the coefficient degree
shifted by the degree of the corresponding Novikov monomial. -/
@[expose] def totalDegreeNovikovPiece {K R M : Type*} [CommRing K] [Ring R] [Algebra K R]
    [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    (curveDegree : M →+ ℤ) (d : ℤ) :
    Submodule K (TauCeti.NovikovSeries R M energy) where
  carrier := {f | ∀ q, f.coeff q ∈ grading (d - curveDegree q)}
  zero_mem' := fun q => by
    rw [TauCeti.NovikovSeries.coeff_zero]
    exact (grading _).zero_mem
  add_mem' := fun {f g} hf hg q => by
    rw [TauCeti.NovikovSeries.coeff_add]
    exact (grading _).add_mem (hf q) (hg q)
  smul_mem' := fun a f hf q => by
    rw [TauCeti.NovikovSeries.coeff_smul]
    exact (grading _).smul_mem a (hf q)

/-- The Novikov Cauchy product respects the total grading. -/
@[expose] instance totalDegreeNovikovPieceGradedMonoid {K R M : Type*} [CommRing K] [Ring R]
    [Algebra K R] [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    [SetLike.GradedMonoid grading] (curveDegree : M →+ ℤ) :
    SetLike.GradedMonoid (totalDegreeNovikovPiece energy grading curveDegree) where
  one_mem := by
    classical
    intro q
    rw [TauCeti.NovikovSeries.coeff_one]
    split
    · subst q
      simpa only [map_zero, sub_zero] using (SetLike.one_mem_graded grading)
    · exact (grading _).zero_mem
  mul_mem := by
    classical
    intro i j f g hf hg q
    rw [TauCeti.NovikovSeries.coeff_mul]
    apply Submodule.sum_mem
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    have hq : p.1 + p.2 = q := hp.1
    have hdeg : i - curveDegree p.1 + (j - curveDegree p.2) = i + j - curveDegree q := by
      rw [← hq, map_add]
      abel
    rw [← hdeg]
    exact SetLike.mul_mem_graded (hf p.1) (hg p.2)





end HodgeAtoms

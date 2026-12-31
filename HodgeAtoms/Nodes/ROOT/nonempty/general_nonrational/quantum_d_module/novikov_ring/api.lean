module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- The geometric Novikov ring is the finite-degree subalgebra for its tangent
grading and ample energy. -/
theorem novikovRing_eq_finiteDegreeSubalgebra
    (R : Type*) [CommRing R] {k : Type u} [Field k]
    (Y : Over (Spec (.of k))) [IsProper Y.hom]
    (N : ℕ) [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A) :
    novikovRing R Y N A hA =
      HodgeAtoms.ESeries.finiteDegreeSubalgebra (R := R)
        (novikov_ring.actualNovikovGrading Y N)
        (energyOnEffectiveNumericalClasses Y.hom A) := by
  exact novikovRing.eq_def R Y N A hA

/-- Every element of the graded Novikov ring meets only finitely many values
of the actual tangent grading on its support: it is a finite sum of
homogeneous series, not a general element of the energy completion. -/
theorem novikovRing_finiteGradingImage
    (R : Type*) [CommRing R] {k : Type u} [Field k]
    (Y : Over (Spec (.of k))) [IsProper Y.hom]
    (N : ℕ) [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A)
    (x : ↥(novikovRing R Y N A hA)) :
    (novikov_ring.actualNovikovGrading Y N ''
      Function.support (fun d => x.val.coeff d)).Finite := by
  have hx : x.val ∈ HodgeAtoms.ESeries.finiteDegreeSubalgebra (R := R)
      (novikov_ring.actualNovikovGrading Y N)
      (energyOnEffectiveNumericalClasses Y.hom A) := by
    rw [← novikovRing_eq_finiteDegreeSubalgebra R Y N A hA]
    exact x.2
  have hx2 : (novikov_ring.actualNovikovGrading Y N '' x.val.support).Finite :=
    hx
  have hsupp : x.val.support = Function.support (fun d => x.val.coeff d) := by
    ext d
    simp [TauCeti.NovikovSeries.mem_support]
  rwa [hsupp] at hx2

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

module

public import HodgeAtoms.Nodes.«def».concept.castelnuovo_mumford_regular_ideal_sheaf
import all HodgeAtoms.Nodes.«def».concept.castelnuovo_mumford_regular_ideal_sheaf
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Unfolding equation for Castelnuovo–Mumford regularity of a coherent sheaf on projective space. -/
theorem castelnuovoMumfordRegularIdealSheaf_def
    (K : Type u) [Field K] (N : ℕ) (m : ℤ)
    (F : FinitelyPresentedSheaf
      (@Proj
        (MvPolynomial (Fin (N + 1)) K)
        (Submodule K (MvPolynomial (Fin (N + 1)) K))
        inferInstance inferInstance inferInstance
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
        (MvPolynomial.gradedAlgebra))) :
    castelnuovoMumfordRegularIdealSheaf K N m F =
      ∀ i : ℕ, 0 < i →
        Subsingleton
          (Scheme.Modules.Cohomology
            (TauCeti.SheafOfModules.tensorProduct
              (@Proj
                (MvPolynomial (Fin (N + 1)) K)
                (Submodule K (MvPolynomial (Fin (N + 1)) K))
                inferInstance inferInstance inferInstance
                (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.gradedAlgebra)).sheaf
              F.obj
              (@Proj.twistingSheaf
                (MvPolynomial (Fin (N + 1)) K)
                (Submodule K (MvPolynomial (Fin (N + 1)) K))
                inferInstance inferInstance inferInstance
                (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.gradedAlgebra)
                (m - (i : ℤ))))
            i) := by
  rfl

/-- Characterisation of Castelnuovo–Mumford `m`-regularity on projective space. -/
theorem castelnuovoMumfordRegularIdealSheaf_iff
    (K : Type u) [Field K] (N : ℕ) (m : ℤ)
    (F : FinitelyPresentedSheaf
      (@Proj
        (MvPolynomial (Fin (N + 1)) K)
        (Submodule K (MvPolynomial (Fin (N + 1)) K))
        inferInstance inferInstance inferInstance
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
        (MvPolynomial.gradedAlgebra))) :
    castelnuovoMumfordRegularIdealSheaf K N m F ↔
      ∀ i : ℕ, 0 < i →
        Subsingleton
          (Scheme.Modules.Cohomology
            (TauCeti.SheafOfModules.tensorProduct
              (@Proj
                (MvPolynomial (Fin (N + 1)) K)
                (Submodule K (MvPolynomial (Fin (N + 1)) K))
                inferInstance inferInstance inferInstance
                (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.gradedAlgebra)).sheaf
              F.obj
              (@Proj.twistingSheaf
                (MvPolynomial (Fin (N + 1)) K)
                (Submodule K (MvPolynomial (Fin (N + 1)) K))
                inferInstance inferInstance inferInstance
                (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
                (MvPolynomial.gradedAlgebra)
                (m - (i : ℤ))))
            i) := by
  rw [castelnuovoMumfordRegularIdealSheaf_def]

end HodgeAtoms

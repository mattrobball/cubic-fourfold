module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- A coherent sheaf `F` on projective space `P^N_K` is `m`-regular when every positive
cohomology group of `F ⊗ O(m-i)` vanishes. Coherent sheaves are represented by Tau Ceti's
finitely presented sheaves on this locally Noetherian projective space, and `O(k)` is the
existing local-fraction twist sheaf on `Proj` of the homogeneous polynomial ring. -/
@[blueprint "change.1ef1222e34a01f1fe2a6a4ec"]
noncomputable def castelnuovoMumfordRegularIdealSheaf
    (K : Type u) [Field K] (N : ℕ) (m : ℤ)
    (F : TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
      (@AlgebraicGeometry.Proj
        (MvPolynomial (Fin (N + 1)) K)
        (Submodule K (MvPolynomial (Fin (N + 1)) K))
        inferInstance inferInstance inferInstance
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)
        (MvPolynomial.gradedAlgebra))) : Prop :=
  ∀ i : ℕ, 0 < i →
    Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.SheafOfModules.tensorProduct
          (@AlgebraicGeometry.Proj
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
        i)

end HodgeAtoms

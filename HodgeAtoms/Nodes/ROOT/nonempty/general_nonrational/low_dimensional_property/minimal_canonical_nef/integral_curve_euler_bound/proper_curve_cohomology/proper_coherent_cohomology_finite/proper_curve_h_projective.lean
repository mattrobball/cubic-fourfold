module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Countable
public import Mathlib.Data.Fintype.Order
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

public section

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective"]
theorem HodgeAtoms.proper_curve_h_projective
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsProper f] (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
      IsClosedImmersion i ∧
        i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) = f := by
  obtain ⟨n, j, hj⟩ :=
    HodgeAtoms.separated_curve_h_quasi_projective k X f hdim
  let g : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (.of k) :=
    Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))
  have hcomp : j ≫ g = f := by
    simpa [g] using hj.2
  have hgSeparated : IsSeparated g := by infer_instance
  have hcompProper : IsProper (j ≫ g) := by
    rw [hcomp]
    infer_instance
  have hjProper : IsProper j := @IsProper.of_comp _ _ _ j g hcompProper hgSeparated
  have hjClosed : IsClosed (Set.range j) := by
    have hjUniversallyClosed : UniversallyClosed j := hjProper.toUniversallyClosed
    exact (@Scheme.Hom.isClosedMap _ _ j hjUniversallyClosed).isClosed_range
  have hjImmersion : IsImmersion j := hj.1
  refine ⟨n, j, ?_, ?_⟩
  · exact IsClosedImmersion.iff_isPreimmersion.mpr
      ⟨hjImmersion.toIsPreimmersion, hjClosed⟩
  · simpa [g] using hcomp

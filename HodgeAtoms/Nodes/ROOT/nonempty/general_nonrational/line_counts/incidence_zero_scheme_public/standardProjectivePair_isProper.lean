module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Encodable.Pi
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra


/-- The product `P^a × P^b` of standard complex projective spaces is proper over `Spec ℂ`,
through its first projection. -/
theorem standardProjectivePair_isProper (a b : ℕ) :
    IsProper (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
      (standardProjectiveO1 a).1.hom) := by
  have : IsProper (standardProjectiveO1 a).1.hom := by
    change IsProper (Proj.toSpecCoeff (homogeneousSubmodule (Fin (a + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec a ℂ))
  have : IsProper (standardProjectiveO1 b).1.hom := by
    change IsProper (Proj.toSpecCoeff (homogeneousSubmodule (Fin (b + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec b ℂ))
  infer_instance


end HodgeAtoms

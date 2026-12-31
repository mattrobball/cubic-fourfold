module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Hironaka.Algebra.Proj.BaseChange

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The standard degree-one twisting bundle on complex projective space is ample. -/
@[blueprint "standard_projective_o1_ample"]
theorem standardProjectiveO1_isAmple (N : ℕ) :
    (LineBundleClass.mk (standardProjectiveO1 N).2).IsAmple := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let : Algebra.FiniteType (A 0) (MvPolynomial (Fin (N + 1)) ℂ) :=
    ProjectiveSpace.degreeZeroFiniteType (Fin (N + 1)) ℂ
  let : CompactSpace (Proj A) := QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero A)
  have hmem (i : Fin (N + 1)) : MvPolynomial.X i ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℂ i)
  have hcover := Proj.iSup_basicOpen_eq_top A (MvPolynomial.X (R := ℂ) (σ := Fin (N + 1)))
    (Proj.irrelevant_le_span_range_X (Fin (N + 1)) ℂ)
  rw [standardProjectiveO1.eq_def]
  exact Proj.isAmple_twistingSheaf (fun i : Fin (N + 1) => MvPolynomial.X i)
    hmem hcover Nat.one_pos

end HodgeAtoms

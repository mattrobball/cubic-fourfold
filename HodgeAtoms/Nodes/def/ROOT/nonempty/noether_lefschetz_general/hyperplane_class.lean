module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The rational Betti first Chern class of the pullback of the Serre twist along a projective
embedding of a smooth complex scheme. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class"]
noncomputable def HodgeAtoms.hyperplaneClass
    (X : Over (Spec (.of ℂ))) [Smooth X.hom] {n : ℕ}
    (i : X ⟶ (standardProjectiveO1 n).1) [IsClosedImmersion i.left] :
    (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 := by
  haveI : IsProper (standardProjectiveO1 n).1.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
  haveI : IsProper X.hom := by
    rw [← Over.w i]
    infer_instance
  have hSeparated : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
    infer_instance
  let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 n).2
  exact HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X hSeparated L

end

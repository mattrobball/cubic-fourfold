module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation

public section

open AlgebraicGeometry CategoryTheory Limits

universe u v w

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra


section bridge

variable (k : Type u) [Field k] (n : ℕ)




noncomputable abbrev projMvPolynomialOver :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) :=
  ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k)
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩





end bridge


end HodgeAtoms

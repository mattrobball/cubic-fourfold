module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation_public.homogeneousParameterTranslation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms







/-- `homogeneousParameterTranslation R b` promoted to an `R`-algebra automorphism of
`HomogeneousParameterLocalization R`. -/
def homogeneousParameterTranslationAlgEquiv (R : Type*) [CommRing R] (b : ℤ) :
    HomogeneousParameterLocalization R ≃ₐ[R] HomogeneousParameterLocalization R :=
  AlgEquiv.ofRingEquiv (e := homogeneousParameterTranslation R b) (fun c => by
      change homogeneousParameterTranslation R b
        (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (MvPolynomial.C c)) =
        algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R) (MvPolynomial.C c)
      unfold homogeneousParameterTranslation
      dsimp only
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      congr 1
      simp [AlgebraicGeometry.ProjectiveSpace.shearEquiv_apply,
        AlgebraicGeometry.ProjectiveSpace.shearAlgHom])


end HodgeAtoms

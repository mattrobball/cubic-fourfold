module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import HodgeAtoms.Nodes.«change».«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The ambient cotangent sheaf pulled back along any morphism to projective five-space has
constant rank five. -/
@[blueprint "cubic_ambient_cotangent_fixed_rank"]
theorem cubicAmbientCotangentFixedRank
    (T : Scheme) (f : T ⟶ Proj A) :
    let P : Scheme := Proj A
    let pP : P ⟶ Spec (CommRingCat.of ℂ) := Proj.toSpecCoeff A
    let Ω_P : P.Modules :=
      (letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; P.relativeDifferentials ℂ)
    let B : T.Modules := (Scheme.Modules.pullback f).obj Ω_P
    ∃ hB : Scheme.Modules.isFiniteLocallyFree T B,
      FiniteLocallyFreeSheaf.isConstantRank T 5 (⟨B, hB⟩ : FiniteLocallyFreeSheaf T) := by
  intro P pP Ω B
  let : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩
  have hs : SmoothOfRelativeDimension 5 (Proj.toSpecCoeff A) := by
    rw [Proj.toSpecCoeff_def]
    exact projectiveSpace_toSpec_smoothOfRelativeDimension 5 ℂ
  let : SmoothOfRelativeDimension 5 (P ↘ Spec (CommRingCat.of ℂ)) := hs
  let E := (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ P 5)
  have underlying : E.obj.obj = B := by
    dsimp only [E]
    rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  rw [← underlying]
  exact ⟨E.obj.property, E.property⟩

end HodgeAtoms

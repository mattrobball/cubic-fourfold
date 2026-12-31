module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.QuasiIso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# The canonical ordered Čech analytification comparison

The source and target are the existing ordered Čech complexes of the algebraic
local-fraction twisting sheaf and its native analytic pullback. Homology is the native
homology of those same complexes. The geometric and comparison facts are proved separately.
-/

@[expose] public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial RingHom
open TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms








/-- Scalar multiplication on the terms of an additive cochain complex, when the
actual term modules and differential scalar laws are given, forms a chain endomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.scalar_chain_endomorphism"]
noncomputable def scalarChainEndomorphismGeneric {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex AddCommGrpCat c)
    (M : ∀ i, Module ℂ ↑(C.X i))
    (dsmul : ∀ i j, c.Rel i j → ∀ (a : ℂ) (x : ↑(C.X i)),
      (C.d i j).hom (a • x) = a • (C.d i j).hom x)
    (a : ℂ) : C ⟶ C := by
  refine { f := fun i => ?_, comm' := ?_ }
  · letI : Module ℂ ↑(C.X i) := M i
    exact AddCommGrpCat.ofHom
      ((a • (LinearMap.id : ↑(C.X i) →ₗ[ℂ] ↑(C.X i))).toAddMonoidHom)
  · intro i j hij
    ext x
    exact dsmul i j hij a x

/-- The scalar action on homology induced by the actual scalar chain endomorphisms. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.scalar_chain_homology_end_ring_hom"]
noncomputable def scalarChainHomologyEndRingHom {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex AddCommGrpCat c)
    (M : ∀ i, Module ℂ ↑(C.X i))
    (dsmul : ∀ i j, c.Rel i j → ∀ (a : ℂ) (x : ↑(C.X i)),
      (C.d i j).hom (a • x) = a • (C.d i j).hom x)
    (q : ι) [C.HasHomology q] : ℂ →+* AddMonoid.End ↑(C.homology q) := by
  let scalarChain := scalarChainEndomorphismGeneric C M dsmul
  have h_one : scalarChain 1 = 𝟙 C := by
    apply HomologicalComplex.hom_ext
    intro i
    let : Module ℂ ↑(C.X i) := M i
    ext x
    simp [scalarChain, scalarChainEndomorphismGeneric]
  have h_mul (a b : ℂ) : scalarChain (a * b) = scalarChain a ≫ scalarChain b := by
    apply HomologicalComplex.hom_ext
    intro i
    let : Module ℂ ↑(C.X i) := M i
    ext x
    simp [scalarChain, scalarChainEndomorphismGeneric, smul_smul, mul_comm]
  have h_zero : scalarChain 0 = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    let : Module ℂ ↑(C.X i) := M i
    ext x
    simp [scalarChain, scalarChainEndomorphismGeneric]
  have h_add (a b : ℂ) : scalarChain (a + b) = scalarChain a + scalarChain b := by
    apply HomologicalComplex.hom_ext
    intro i
    let : Module ℂ ↑(C.X i) := M i
    ext x
    simp [scalarChain, scalarChainEndomorphismGeneric, add_smul]
  refine {
    toFun a := (HomologicalComplex.homologyMap (scalarChain a) q).hom
    map_one' := by rw [h_one, HomologicalComplex.homologyMap_id]; rfl
    map_mul' a b := ?_
    map_zero' := by rw [h_zero, HomologicalComplex.homologyMap_zero]; rfl
    map_add' a b := by rw [h_add, HomologicalComplex.homologyMap_add]; rfl
  }
  apply AddMonoid.End.ext
  intro x
  change (HomologicalComplex.homologyMap (scalarChain (a * b)) q).hom x =
    (HomologicalComplex.homologyMap (scalarChain a) q).hom
      ((HomologicalComplex.homologyMap (scalarChain b) q).hom x)
  have h_chain : scalarChain (a * b) = scalarChain b ≫ scalarChain a := by
    rw [mul_comm a b]
    exact h_mul b a
  rw [h_chain, HomologicalComplex.homologyMap_comp]
  rfl















end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_complex_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_laurent_cech_comparisonChild1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.top_laurent_cohomology_basis
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.top_laurent_class_representative
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Algebra.Order.Module
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.Preadditive

@[expose] public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In degree five of the standard ordered Čech complex, the classes of the Laurent
monomials with six strictly negative exponents of total degree `k` form a basis. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.top_laurent_basis_identification"]
theorem projectiveSpaceTopLaurentBasisIdentification (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let F := Proj.twistingSheaf A k
    let F_sh : Sheaf (Opens.grothendieckTopology (Proj A).toTopCat) AddCommGrpCat.{0} :=
      (SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F
    let U : Fin 6 → Opens (Proj A).toTopCat := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let U05 : Opens (Proj A).toTopCat := ⨅ i : Fin 6, U i
    let E5 := {a : Fin 6 → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = -k}
    let xinv : E5 → Γ(F, U05) := fun a =>
      projLaurentMonomialSection 5 k (fun i => -a.1 i)
        (by simp [Finset.sum_neg_distrib, a.2.2]) U05 (fun i _ => iInf_le U i) (1 : ℂ)
    let K := (strictMonoCechComplexFunctor U).obj F_sh.obj
    let c : E5 → K.X 5 := fun a => (orderedCechDegreeIso F_sh.obj U 5).hom.hom fun t =>
      F.presheaf.map (homOfLE (show (⨅ b : Fin 6, U (t b)) ≤ U05 from le_iInf fun i => by
          obtain ⟨b, rfl⟩ := Finite.injective_iff_surjective.mp t.injective i
          exact iInf_le (fun b : Fin 6 => U (t b)) b)).op (xinv a)
    letI : Module ℂ ↑(K.homology 5) :=
      Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
        Module ℂ ↑(C.homology 5)) (ordered_complex_identification k))
        (orderedCechAlgebraicHomologyModule k 5)
    ∃ b : Module.Basis E5 ℂ ↑(K.homology 5),
      ∀ a, ∃ z : K.cycles 5, (K.iCycles 5).hom z = c a ∧
        b a = (K.homologyπ 5).hom z := by
  classical
  intro A F F_sh U U05 E5 xinv K c
  let p := Proj.toSpecZero A ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
  letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let Eneg := {a : Fin 6 → ℤ // (∀ i, a i < 0) ∧ ∑ i, a i = k}
  let negE : E5 ≃ Eneg :=
    { toFun := fun a =>
        ⟨fun i => -a.1 i,
          (fun i => neg_lt_zero.mpr (a.2.1 i)),
          by simp [Finset.sum_neg_distrib, a.2.2]⟩
      invFun := fun a =>
        ⟨fun i => -a.1 i,
          (fun i => neg_pos.mpr (a.2.1 i)),
          by simp [Finset.sum_neg_distrib, a.2.2]⟩
      left_inv := by intro a; apply Subtype.ext; funext i; simp
      right_inv := by intro a; apply Subtype.ext; funext i; simp }
  letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
  obtain ⟨bH, hbH⟩ := projectiveSpaceTopLaurentCohomologyBasis k
  letI : Module ℂ ↑(K.homology 5) :=
    Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
      Module ℂ ↑(C.homology 5)) (ordered_complex_identification k))
      (orderedCechAlgebraicHomologyModule k 5)
  obtain ⟨e, he⟩ := algebraic_cech_comparison k 5
  let b : Module.Basis E5 ℂ ↑(K.homology 5) := bH.map e.symm
  obtain ⟨eRep, heRep, hPointwise⟩ := projectiveSpaceTopLaurentClassRepresentative k
  have hMapEq : eRep.toAddEquiv.toAddMonoidHom = e.toAddEquiv.toAddMonoidHom :=
    heRep.trans he.symm
  have hEq : eRep = e := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun f : ↑(K.homology 5) →+ _ => f x) hMapEq
  refine ⟨b, ?_⟩
  intro a
  have hrep : ∃ z : K.cycles 5,
      (K.iCycles 5).hom z = c a ∧ e ((K.homologyπ 5).hom z) = bH a := by
    obtain ⟨z, hz, hval⟩ := hPointwise a
    refine ⟨z, hz, ?_⟩
    rw [hEq] at hval
    rw [← hbH a] at hval
    exact hval
  obtain ⟨z, hz, hclass⟩ := hrep
  refine ⟨z, hz, ?_⟩
  apply e.injective
  rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  exact hclass.symm

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Std.Sat.CNF.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degreeZero_model_mem
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage
import StacksFrontier.AlgebraicGeometry.Morphisms.ConstantOnFibres
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import TauCeti.AlgebraicGeometry.Curves.Prestable

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- A degree-zero stable map family is pulled back from a map on its base. -/
@[blueprint "degree_zero_family_map_factors_through_base"]
theorem degreeZeroFamilyMapFactorsThroughBase
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (U : Over (Spec (.of ℂ)))
    (ξ : MarkedMapObject Y.structureMap U.hom n)
    (hdeg : (markedMapDegreeObjectProperty Y.structureMap n
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))).prop
        ⟨op U⟩ ξ) :
    ∃ (y : U.left ⟶ Y.scheme) (hy : y ≫ Y.structureMap = U.hom),
      ξ.of.obj.map = ξ.of.obj.curve.toBase ≫
        pullback.lift y (𝟙 U.left) (by simpa using hy) := by
  set π : ξ.of.obj.curve.total ⟶ U.left := ξ.of.obj.curve.toBase with hπdef
  set f : ξ.of.obj.curve.total ⟶ Y.scheme :=
    ξ.of.obj.map ≫ pullback.fst Y.structureMap U.hom with hfdef
  have : PrestableFamily π := inferInstanceAs (PrestableFamily ξ.of.obj.curve.toBase)
  have : GeometricallyReduced π :=
    AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsIso π.c :=
    (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback π).1
  have hiso : ∀ W : U.left.Opens, IsIso (π.app W) := fun W ↦ inferInstance
  have hg : ∀ x x' : ξ.of.obj.curve.total, π.base x = π.base x' → f.base x = f.base x' := by
    intro x x' hxx
    exact degreeZero_model_mem Y n U ξ hdeg x x' hxx
  obtain ⟨y, hyπ, -⟩ := Stacks.AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_constantOnFibres π f
    (Scheme.Hom.isClosedMap π) hiso hg
  have hπU : π ≫ U.hom = f ≫ Y.structureMap := by
    have hw : ξ.of.obj.map ≫ pullback.snd Y.structureMap U.hom = π := ξ.of.obj.w
    calc π ≫ U.hom = ξ.of.obj.map ≫ pullback.snd Y.structureMap U.hom ≫ U.hom := by
          rw [← Category.assoc, hw]
      _ = ξ.of.obj.map ≫ (pullback.fst Y.structureMap U.hom ≫ Y.structureMap) := by
          rw [pullback.condition]
      _ = f ≫ Y.structureMap := by simp [hfdef, Category.assoc]
  have hcomp : π ≫ (y ≫ Y.structureMap) = π ≫ U.hom := by
    rw [← Category.assoc, hyπ]
    exact hπU.symm
  have hy : y ≫ Y.structureMap = U.hom := Stacks.AlgebraicGeometry.Scheme.Hom.ext_of_comp_eq_comp π hiso hcomp
  refine ⟨y, hy, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hyπ.symm
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
    exact ξ.of.obj.w

end HodgeAtoms

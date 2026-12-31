module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.UniformSpace.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w




/-- The canonical two-term conormal distinguished triangle with the specified
vertex isomorphisms. -/
def isTwoTermConormalTriangleWith {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G)
    (T : Triangle (DerivedCategory.{w} E))
    (e₁ : T.obj₁ ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (e₂ : T.obj₂ ≅ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))
    (e₃ : T.obj₃ ≅ ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) : Prop :=
  let P := (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let shiftM := (DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
    ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M
  T ∈ distTriang (DerivedCategory.{w} E) ∧
  (∃ (ι : (CochainComplex.singleFunctor E 0).obj G ⟶ P),
    ι.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
      (HomologicalComplex.doubleXIso₁ d hrel (by decide)).inv ∧
    T.mor₁ = e₁.hom ≫ (DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫
      DerivedCategory.Q.map ι ≫ e₂.inv) ∧
  (∃ π : P ⟶ (CochainComplex.singleFunctor E (-1)).obj M,
    π.f (-1) = (HomologicalComplex.doubleXIso₀ d hrel).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv ∧
    T.mor₂ = e₂.hom ≫ DerivedCategory.Q.map π ≫ shiftM.hom ≫ e₃.inv) ∧
  T.mor₃ = e₃.hom ≫ ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧' ≫
    e₁.inv⟦(1 : ℤ)⟧'











end HodgeAtoms.Stack

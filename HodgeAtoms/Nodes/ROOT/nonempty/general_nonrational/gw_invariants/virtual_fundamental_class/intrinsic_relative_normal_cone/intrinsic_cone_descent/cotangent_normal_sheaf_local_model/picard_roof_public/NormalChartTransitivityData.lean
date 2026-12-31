module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w












/-- The chart maps and identifications used to compare the transitivity triangle with
the two-term complex of a conormal differential. -/
structure NormalChartTransitivityData {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G) (LU : DerivedCategory.{w} E) where
  LPpull : DerivedCategory.{w} E
  LUtoSource : DerivedCategory.{w} E
  LUP : DerivedCategory.{w} E
  etaleIso : LU ≅ LUtoSource
  ambientMap : LPpull ⟶ LUtoSource
  immersionMap : LUtoSource ⟶ LUP
  smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G
  conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
    ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧
  conormalMap : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))
  transitivityComparison : isConormalTransitivityComparison d etaleIso ambientMap immersionMap
    smoothIso conormalTruncIso conormalMap



end HodgeAtoms.Stack

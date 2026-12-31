module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.RelativeDifferenceInducesConeHomotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Triangulated.Subcategory
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack




/-- The pulled-back conormal maps, their first-order difference, and its
induced quotient homotopy. -/
structure RelativeAmbientConeHomotopy (X : Scheme.{0}) where
  I : X.Modules
  I' : X.Modules
  V : X.Modules
  V' : X.Modules
  d : I ⟶ V
  d' : I' ⟶ V'
  dq₀ : V ⟶ V'
  dq₁ : V ⟶ V'
  di₀ : I ⟶ I'
  di₁ : I ⟶ I'
  hchain₀ : di₀ ≫ d' = d ≫ dq₀
  hchain₁ : di₁ ≫ d' = d ≫ dq₁
  chainHomotopy : RelativeConeDualChainHomotopy
    (Arrow.homMk (f := Arrow.mk d) (g := Arrow.mk d') di₀ dq₀ hchain₀)
    (Arrow.homMk (f := Arrow.mk d) (g := Arrow.mk d') di₁ dq₁ hchain₁)
  cone : RelativeDifferenceInducesConeHomotopy d' d dq₀ dq₁ di₀ di₁
    chainHomotopy.hom chainHomotopy.right_comm chainHomotopy.comm.symm





end HodgeAtoms.Stack

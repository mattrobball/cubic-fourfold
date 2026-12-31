module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g


/-- Pull back a map of differential sheaves across the commuting square of schemes. -/
def pullbackAmbientDifferential {P P' U U' : Scheme.{0}}
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = h ≫ i) (Ω : P.Modules) (Ω' : P'.Modules)
    (Ωmap : (PB q).obj Ω ⟶ Ω') :
    (PB h).obj ((PB i).obj Ω) ⟶ (PB i').obj Ω' :=
  (PBComp h i).hom.app Ω ≫
    (Scheme.Modules.pullbackCongr sq.symm).hom.app Ω ≫
    (PBComp i' q).inv.app Ω ≫ (PB i').map Ωmap






end HodgeAtoms.Stack

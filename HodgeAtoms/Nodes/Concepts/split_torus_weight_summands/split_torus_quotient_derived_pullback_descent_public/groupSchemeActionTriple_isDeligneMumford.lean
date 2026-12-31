module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u


/-- The iterated 2-fibre product `(G ×_S G) ×_S Y` in stacks over `S` is
Deligne–Mumford when `Y` is Deligne–Mumford. Here `G` is a group object in schemes over `S`. -/
theorem groupSchemeActionTriple_isDeligneMumford {S : Scheme.{u}} (G : Grp (Over S))
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    IsDeligneMumford (tripDom (S := S) (G := G.X) Y.toBase) := by
  have hSq : IsDeligneMumford (gSq (S := S) (G := G.X)) :=
    dmStackFibreProduct_isDeligneMumford
      (groupToBase (S := S) (G := G.X)) (groupToBase (S := S) (G := G.X))
      (schemeStack_isDeligneMumford G.X.left) (schemeStack_isDeligneMumford S)
      (schemeStack_isDeligneMumford G.X.left)
  exact dmStackFibreProduct_isDeligneMumford
    (gSqToS (S := S) (G := G.X)) Y.toBase hSq (schemeStack_isDeligneMumford S) hY






end HodgeAtoms

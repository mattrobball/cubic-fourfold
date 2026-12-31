module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

namespace HodgeAtoms

universe u



/-- Equivariance of a morphism `f : K₁ ⟶ K₂` in `D(X)` with respect to two
`EquivariantActionGroupoidDescent` structures for the same action `action`. -/
def IsEquivariantDerivedHom {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    [hDX : HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    {hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    {hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)}
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    {K₁ K₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc₁ : EquivariantActionGroupoidDescent S G hX action K₁ hProd hDerivedProd
      hTriple hDerivedTriple)
    (desc₂ : EquivariantActionGroupoidDescent S G hX action K₂ hProd hDerivedProd
      hTriple hDerivedTriple)
    (f : K₁ ⟶ K₂) : Prop :=
  letI := hDerivedProd
  let P := (groupSchemeActionProduct G ⟨X, toBase⟩).X
  let Lp := @dmStackDerivedPullback X P (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    hX hProd hDX hDerivedProd
  let La := @dmStackDerivedPullback X P action.smul hX hProd hDX hDerivedProd
  Lp.map f ≫ desc₂.descentIso.hom = desc₁.descentIso.hom ≫ La.map f





end HodgeAtoms

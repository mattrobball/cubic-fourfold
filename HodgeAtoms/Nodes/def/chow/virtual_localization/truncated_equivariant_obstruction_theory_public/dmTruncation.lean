module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
public import Mathlib.Algebra.Homology.SingleHomology
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The pullback of a morphism `E ⟶ τ^{≥-1} L` along `g`, as a morphism to the truncation of the
derived pullback of `L`. -/
def dmTruncatedPullback {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E L : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L) :
    (dmStackDerivedPullback g hX hY).obj E ⟶
      ((DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)).obj
        ((dmStackDerivedPullback g hX hY).obj L) :=
  let pull := dmStackDerivedPullback g hX hY
  let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules Y)).truncGE (-1)
  let cmp := trunc.map (pull.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))
  letI : IsIso cmp := dmDerivedPullbackTruncatedProjection g hX hY L (-1)
  pull.map φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ inv cmp

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}

/-- An equivariant perfect obstruction theory `φ : E ⟶ τ^{≥-1} L_{X/Y}` of an equivariant
morphism, with `E` perfect of amplitude `[-1, 0]`: `E` carries descent along the action groupoid,
`φ` commutes with it and with the truncation of the canonical descent of `L_{X/Y}`, and `φ` is an
isomorphism on `H^0` and an epimorphism on `H^{-1}`. -/
@[blueprint "truncated_equivariant_obstruction_theory"]
structure TruncatedEquivariantObstructionTheory
    (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X) (hFlat : Flat G.hom)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) X.toBase)) where
  /-- A presentation of the relative cotangent complex `L_{X/Y}`. -/
  presentation : RelativeDmCotangentPresentation f
  /-- The complex `E`. -/
  E : DerivedCategory (DifferentialStackModules X.X)
  /-- The descent of `E` along the action groupoid. -/
  descent : EquivariantActionGroupoidDescent S G hX actX E hGX (smallEtaleHasDerivedCategory _)
    hTriple (smallEtaleHasDerivedCategory _)
  /-- The obstruction morphism. -/
  phi : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj
    (presentation.cotangentObject hX hY)
  /-- `E` is perfect of amplitude `[-1, 0]`. -/
  perfect : PerfectAmplitudeComplex X.X hX E
  isoH0 : IsIso ((DerivedCategory.homologyFunctor _ 0).map phi)
  epiHMinus1 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map phi)
  /-- `φ` is equivariant. -/
  equivariant : ∀ B : RelativeDmCotangentPresentation m.onProduct,
    dmTruncatedPullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX phi ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (dmCotangentActionDescent m hX hY hGX hGY presentation B hFlat hTriple).descentIso.hom =
      descent.descentIso.hom ≫ dmTruncatedPullback actX.smul hX hGX phi

/-- The étale module `M`, as an object in degree zero of the derived category. -/
abbrev dmDegreeZero {X : StackInGroupoids.{u}} (M : DifferentialStackModules X) :
    DerivedCategory (DifferentialStackModules X) :=
  (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M




end HodgeAtoms

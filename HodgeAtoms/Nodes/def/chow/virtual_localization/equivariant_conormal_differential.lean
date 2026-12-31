module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.conormal_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- The data of an equivariant conormal differential on a Deligne–Mumford stack `F` with an
action of `G`: two modules with `G`-linearizations and a map from the first to the second. -/
structure EquivariantConormalDifferentialData
    {S : Scheme.{u}} {G : Over S} [GrpObj G] {F : StackInGroupoids.{u}}
    {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (actionF : DmStackGroupAction (G := G) F toBaseF)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hTripleF : IsDeligneMumford (tripDom (G := G) toBaseF)) where
  /-- The conormal module `C_{F/X}`. -/
  conormal : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  /-- The module `i^* Ω_{X/S}`. -/
  differentials :
    SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  /-- The conormal differential `d : C_{F/X} ⟶ i^* Ω_{X/S}`. -/
  differential : conormal ⟶ differentials
  /-- The `G`-linearization of `C_{F/X}`. -/
  conormalLinearization :
    DmStackModuleLinearization S G hF actionF hProdF hTripleF conormal
  /-- The `G`-linearization of `i^* Ω_{X/S}`. -/
  differentialsLinearization :
    DmStackModuleLinearization S G hF actionF hProdF hTripleF differentials

/-- The equivariant conormal differential of a `G`-equivariant closed immersion `i : F ⟶ X` of
Deligne–Mumford stacks over `S`, for a flat group scheme `G` over `S`. The descriptions on scheme
charts are `dm_conormal_module_chart_comparison`, `dm_conormal_differential_chart`,
`dm_chart_square_cartesian` and `dm_conormal_base_change_chart`. -/
@[blueprint "equivariant_conormal_differential"]
def equivariantConormalDifferential
    {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {F X : StackInGroupoids.{u}}
    {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
    {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
    {i : StackInGroupoids.Hom F X}
    {actionF : DmStackGroupAction (G := G) F toBaseF}
    {actionX : DmStackGroupAction (G := G) X toBaseX}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (hTripleF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX)
    (hi : IsClosedImmersion i) :
    EquivariantConormalDifferentialData hF actionF hProdF hTripleF where
  conormal := dmConormalModule i hX hF
  differentials := (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)
  differential := dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX
  conormalLinearization :=
    { lin := equivariantConormalLin hF hX hProdF hProdX e hi
      unit := (equivariantConormalLin_laws hF hX hProdF hProdX hTripleF hTripleX e hi).1
      cocycle := (equivariantConormalLin_laws hF hX hProdF hProdX hTripleF hTripleX e hi).2 }
  differentialsLinearization :=
    { lin := equivariantDifferentialsLin hF hX hProdF hProdX e
      unit := (equivariantDifferentialsLin_laws hF hX hProdF hProdX hTripleF hTripleX e).1
      cocycle := (equivariantDifferentialsLin_laws hF hX hProdF hProdX hTripleF hTripleX e).2 }

end HodgeAtoms

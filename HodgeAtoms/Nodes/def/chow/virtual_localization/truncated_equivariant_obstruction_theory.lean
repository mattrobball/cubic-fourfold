module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import Mathlib.Algebra.Homology.SingleHomology
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Separation.GDelta
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false



variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}



/-- The canonical morphism `L_{X/S} ⟶ Ω_{X/S}` to the relative differentials in degree zero, for
a stack over a scheme and a presentation of its cotangent complex. It sends each generator of
the cotangent complex to its differential. -/
def dmCotangentToDifferentials (hX : IsDeligneMumford X.X)
    (A : RelativeDmCotangentPresentation X.toBase) :
    A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack ⟶
      dmDegreeZero (dmBaseDifferentials hX X.toBase) :=
  let r := inducedEtaleRingedToposMorphism X.toBase (schemeStack_isDeligneMumford S) hX
  (dmCotangentPresentationIso hX (schemeStack_isDeligneMumford S) X.toBase A).inv ≫
    DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_map_exists r.structureMap).choose

/-- A morphism from `L` to a module in degree zero factors uniquely through `τ^{≥-1} L`. -/
@[blueprint "truncation_degree_zero_factorization"]
theorem existsUnique_dmTruncation_desc {X : StackInGroupoids.{u}}
    {L : DerivedCategory (DifferentialStackModules X)} {M : DifferentialStackModules X}
    (g : L ⟶ dmDegreeZero M) :
    ∃! h : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ⟶ dmDegreeZero M,
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app L ≫ h = g := by
  have : DerivedCategory.TStructure.t.IsGE (dmDegreeZero M) (-1) :=
    DerivedCategory.TStructure.t.isGE_of_ge (dmDegreeZero M) (-1) 0 (by omega)
  exact ⟨DerivedCategory.TStructure.t.descTruncGE g (-1),
    DerivedCategory.TStructure.t.π_descTruncGE g (-1),
    fun h hh => DerivedCategory.TStructure.t.from_truncGE_obj_ext
      (hh.trans (DerivedCategory.TStructure.t.π_descTruncGE g (-1)).symm)⟩

/-- The derived pullback of a module in degree zero maps to its pullback in degree zero. -/
def dmDegreeZeroPullback {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (M : DifferentialStackModules X) :
    (dmStackDerivedPullback i hX hF).obj (dmDegreeZero M) ⟶
      dmDegreeZero ((dmModulePullback i hX hF).obj M) := by
  unfold dmModulePullback
  exact ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism i hX hF) 0 M

end HodgeAtoms

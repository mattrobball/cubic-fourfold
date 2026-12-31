module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_finite_type_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.discrete_existence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.dvr_lifting_iff
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianValuativeCriterionUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalPropertyAtlasScheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The valuative existence condition implies universal closedness of a finite-type
algebraic stack with quasi-compact and quasi-separated diagonal. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.valuative_existence_to_universally_closed"]
theorem valuative_existence_to_universallyClosed {B : Scheme.{u}} [IsLocallyNoetherian B]
    (𝒳 : StackOver B)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    StackInGroupoids.Hom.DVRLiftingAfterExtension 𝒳.toBase →
      dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 := by
  intro hval T
  obtain ⟨A⟩ := hft.isAlgebraicStack.nonempty_smoothAtlas
  obtain ⟨R, -⟩ := (hft.isAlgebraicStack.diagonal A.U A.map).2.2 A.U A.map
  obtain ⟨V, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let πR : EtalePresentation R.space := ⟨V, a, ha⟩
  let S₀ : Set Scheme.{u} :=
    Set.range (fun i : Fin 4 => match i with | 0 => B | 1 => A.U | 2 => T.left | 3 => πR.U)
  obtain ⟨site, hsite⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
  have hB : site.Contains B := hsite B ⟨0, rfl⟩
  have hAU : site.Contains A.U := hsite A.U ⟨1, rfl⟩
  have hT : site.Contains T.left := hsite T.left ⟨2, rfl⟩
  have hπU : site.Contains πR.U := hsite πR.U ⟨3, rfl⟩
  have hA : ∃ (A' : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
      (π' : EtalePresentation R'.space), site.Contains A'.U ∧ site.Contains π'.U :=
    ⟨A, R, πR, hAU, hπU⟩
  let f := Stacks.AlgebraicGeometry.Stack.structureMorphism site B hB
    (StacksBridge.toAlgebraicStack.{u, u} site B hB 𝒳 hft.isAlgebraicStack hA)
  have hf : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFiniteType site B hB f :=
    StacksBridge.isFiniteType_toStacks.{u, u} site B hB 𝒳 hft.isAlgebraicStack hA hft
  let _ : ObjectProperty.IsLocal (fun V : Scheme.{u} => IsLocallyNoetherian V)
      (Scheme.precoverage (@Smooth : MorphismProperty Scheme.{u})) :=
    ObjectProperty.IsLocal.of_le Stacks.AlgebraicGeometry.Scheme.smoothPrecoverage_le_fppfPrecoverage
  have h𝒴 : Stacks.AlgebraicGeometry.Stack.HasPropertyOnSomeSchemeAtlas site B hB
      (fun V : Scheme.{u} => IsLocallyNoetherian V)
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} site B hB (Over.mk (𝟙 (site.obj hB)))) :=
    (Stacks.AlgebraicGeometry.Stack.exists_scheme_atlas_iff_scheme.{u, u} site B hB _ _).2
      (inferInstanceAs (IsLocallyNoetherian B))
  have hlift : Stacks.AlgebraicGeometry.Stack.ValuativeCriterion.DiscreteExistence site B hB f :=
    StacksBridge.discreteExistence_toAlgebraicStack.{u, u} site B hB 𝒳 hft hΔ hA (𝒳.dvrLiftingAfterExtension_iff.mp hval)
  have huc : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.UniversallyClosed site B hB f :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_of_discreteExistence
      site B hB f hf h𝒴 hlift
  exact StacksBridge.isClosed_baseChange_of_universallyClosed.{u, u}
    site B hB 𝒳 hft.isAlgebraicStack hA huc T hT

end HodgeAtoms.Stack

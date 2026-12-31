module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_finite_type_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_separated_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.discrete_uniqueness
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianValuativeCriterionSeparated
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalPropertyAtlasScheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The valuative uniqueness condition implies separatedness for a finite-type
Deligne–Mumford stack with quasi-compact and quasi-separated diagonal. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.valuative_uniqueness_to_separated"]
theorem valuative_uniqueness_to_separated {B : Scheme.{u}} [IsLocallyNoetherian B]
    (𝒳 : StackOver B)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack 𝒳.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    (∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ B)
        (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        𝒳.str x = sR → 𝒳.str y = sR →
        ∀ ι : (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj x ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj y,
          ∃! φ : x ≅ y, (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι) →
      dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 := by
  intro hval
  obtain ⟨A⟩ := hft.isAlgebraicStack.nonempty_smoothAtlas
  obtain ⟨R, -⟩ := (hft.isAlgebraicStack.diagonal A.U A.map).2.2 A.U A.map
  obtain ⟨V, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let πR : EtalePresentation R.space := ⟨V, a, ha⟩
  let S₀ : Set Scheme.{u} :=
    Set.range (fun i : Fin 3 => match i with | 0 => B | 1 => A.U | 2 => πR.U)
  obtain ⟨site, hsite⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
  have hB : site.Contains B := hsite B ⟨0, rfl⟩
  have hAU : site.Contains A.U := hsite A.U ⟨1, rfl⟩
  have hπU : site.Contains πR.U := hsite πR.U ⟨2, rfl⟩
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
  have hlift : Stacks.AlgebraicGeometry.Stack.ValuativeCriterion.DiscreteUniqueness site B hB f :=
    StacksBridge.discreteUniqueness_toAlgebraicStack.{u, u} site B hB 𝒳
      hft.isAlgebraicStack hA hval
  have hqs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated site B hB f :=
    StacksBridge.isQuasiSeparated_toAlgebraicStack.{u, u} site B hB 𝒳
      hft.isAlgebraicStack hA hΔ
  have hsep : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated site B hB f :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSeparated_of_discreteUniqueness
      site B hB f h𝒴 hf.1 hqs hlift
  exact (StacksBridge.isSeparated_iff.{u, u} site B hB 𝒳 hft.isAlgebraicStack hA).2 hsep

end HodgeAtoms.Stack

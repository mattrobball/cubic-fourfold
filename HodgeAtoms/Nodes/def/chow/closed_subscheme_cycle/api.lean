module

public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import all HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.WeightingDvrHilbert
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- The coefficient at the image of a generic point of the prescribed dimension
is the length of its local ring. -/
theorem closedSubschemeCycle_apply_of_generic {X Z : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℤ) (z : Z)
    (hz : z ∈ genericPoints Z) (hdim : z ∈ pointsOfDimension Z n) :
    (closedSubschemeCycle i n : AlgebraicCycle X ℤ) (i z) =
      ((Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat : ℤ) := by
  classical
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  dsimp only [closedSubschemeCycle]
  rw [cyclesPushforward_apply]
  change (if z ∈ pointsOfDimension Z n then
    SchemeFundamentalCyclePreparation.genericComponentLengthCycle Z z else 0) = _
  rw [if_pos hdim, SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply Z z hz]

/-- For a closed subscheme with finitely many points over a Jacobson base, the two
dimension conventions agree in degree zero and give the same local multiplicities. -/
@[blueprint "HodgeAtoms.Chow.closedSubschemeCycle_zero_eq_stacks_of_finite"]
theorem closedSubschemeCycle_zero_eq_stacks_of_finite
    (C : Stacks.Chow.ChowSituation.{u}) [JacobsonSpace C.S]
    (hδ : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    {X Z : Scheme.{u}} (p : X ⟶ C.S) [LocallyOfFiniteType p]
    (i : Z ⟶ X) [IsClosedImmersion i] [Finite Z] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian p
    (closedSubschemeCycle i 0).val =
      (Stacks.Chow.cycleAssociatedToClosedSubscheme C p i 0).val := by
  classical
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI := LocallyOfFiniteType.isLocallyNoetherian i
  haveI : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (i ≫ p)
  haveI : DiscreteTopology Z := inferInstance
  ext x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    have hz : IsClosed ({z} : Set Z) := isClosed_singleton
    have hix : IsClosed ({i z} : Set X) := by
      simpa only [Set.image_singleton] using i.isClosedMap _ hz
    have hd := Stacks.Chow.relativeDimension_eq_zero_of_isClosed C hδ p (i z) hix
    have hg := Stacks.Chow.mem_genericPoints_of_discreteTopology z
    refine Eq.trans ?_ ((Stacks.Chow.cycleAssociatedToClosedSubscheme_apply
      C p i 0 ⟨z, hg⟩ hd).trans
        (Stacks.Chow.componentMultiplicity_eq_length_stalk i ⟨z, hg⟩)).symm
    have hm : z ∈ pointsOfDimension Z 0 :=
      mem_pointsOfDimension.mpr ⟨0, by simpa using Scheme.height_of_isClosed hz, rfl⟩
    dsimp only [closedSubschemeCycle]
    rw [cyclesPushforward_apply]
    change (if z ∈ pointsOfDimension Z 0 then
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle Z z else 0) = _
    rw [if_pos hm, SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply Z z hg]
  · dsimp only [closedSubschemeCycle]
    rw [cyclesPushforward_apply_of_notMem_range _ hx]
    change 0 = Stacks.Chow.closedSubschemeCycleCoeff C p i 0 x
    rw [Stacks.Chow.closedSubschemeCycleCoeff, dif_neg]
    rintro ⟨z, hz, -⟩
    exact hx ⟨z.val, hz⟩

/-- A nonzero coefficient of a closed-subscheme cycle comes from a component generic point. -/
theorem closedSubschemeCycle_exists_genericPoint_of_ne_zero
    {X Z : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℤ) (x : X) (hx : (closedSubschemeCycle i n : AlgebraicCycle X ℤ) x ≠ 0) :
    ∃ z : Z, z ∈ genericPoints Z ∧ i z = x := by
  classical
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  by_contra hn
  apply hx
  by_cases hr : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hr
    have hz : z ∉ genericPoints Z := by
      intro hz
      exact hn ⟨z, hz, rfl⟩
    dsimp only [closedSubschemeCycle]
    rw [cyclesPushforward_apply]
    change (if z ∈ pointsOfDimension Z n then
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle Z z else 0) = 0
    rw [SchemeFundamentalCyclePreparation.genericComponentLengthCycle_eq_zero_of_not_mem_genericPoints Z z hz]
    simp
  · dsimp only [closedSubschemeCycle]
    exact cyclesPushforward_apply_of_notMem_range _ hr

end HodgeAtoms.Chow

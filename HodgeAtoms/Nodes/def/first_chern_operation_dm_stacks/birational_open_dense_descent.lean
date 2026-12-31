module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_open_dense_descent_chart_homeomorph
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_open_dense_descent_topological
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `φ : X ⟶ Y` be a morphism of Deligne–Mumford stacks and `j : V ⟶ Y` a representable open
immersion from a Deligne–Mumford stack whose induced point map `jPts : |V| → |Y|` has dense range
and over which the second projection `X ×_Y V ⟶ V` is an equivalence on every fibre. If `fPts : |X|
→ |Y|` is the continuous point map induced by `φ`, then every dense open subset `B'` of `|X|`
descends to a dense open subset `B` of `|Y|` contained in the image of `jPts` whose preimage
`fPts ⁻¹' B` is contained in `B'`. -/
@[blueprint "birational_open_dense_descent"]
theorem birational_open_dense_descent
    {X Y V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (hV : IsDeligneMumford V)
    (φ : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom V Y)
    (hj : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor j)
    (hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨b⟩).toFunctor.IsEquivalence)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s)
    (hjDense : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology Y) _ jPts)
    (B' : Set (dmFiniteTypeProperStacks.points X))
    (hB'Open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) B')
    (hB'Dense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) B') :
    ∃ B : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) B ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) B ∧
      B ⊆ Set.range jPts ∧
      fPts ⁻¹' B ⊆ B' := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  have hRangeOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) (Set.range jPts) :=
    HodgeAtoms.Stack.IntegralSubstack.representableOpenImmersion_points_range_isOpen
      j hj jPts hjPtsEq
  have hRangeDense : Dense (Set.range jPts) := by
    simpa [DenseRange, Dense] using hjDense
  obtain ⟨O, hO, hOOpen, e, he⟩ :=
    HodgeAtoms.Stack.birationalOpenDenseDescent_chartHomeomorph
      φ j hj hEq fPts hfPts hfPtsEq jPts hjPtsEq
  exact HodgeAtoms.Stack.birationalOpenDenseDescent_topological
    fPts (Set.range jPts) hRangeOpen hRangeDense O hOOpen hO e he B' hB'Open hB'Dense

end HodgeAtoms.Stack

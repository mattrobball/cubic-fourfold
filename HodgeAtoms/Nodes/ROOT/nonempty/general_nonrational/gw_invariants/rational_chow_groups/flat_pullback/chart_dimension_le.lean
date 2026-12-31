module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_pullback_component_chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_pullback_component_dimension_le_from_chart
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Etale-chart reduction for the upper dimension bound: the component `Z` is dominated by
a scheme chart over a pure-relative-dimension scheme map whose base has the dimension of `V`. -/
@[blueprint "flat_pullback_chart_dimension_le"]
theorem flat_pullback_chart_dimension_le
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z) :
    ∃ (T U : Scheme.{u}) (g : U ⟶ T),
      IsLocallyNoetherian T ∧ IsLocallyNoetherian U ∧ PureRelativeDimension n g ∧
        topologicalKrullDim T = V.dimension ∧ Z.dimension ≤ topologicalKrullDim U := by
  obtain ⟨T, t, hTnoeth, htE, htS, hTdim, U, p, hUnoeth, hpE, hpS, hPure⟩ :=
    flat_pullback_component_chart_exists K hX hY f n hn V
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    t.vcomp (V.W.inclusionOver Y).left
  let g : U ⟶ T := yoneda.preimage (homOfStrongTrans
    (X := yoneda.obj U) (Y := yoneda.obj T)
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))
  have hUdim : Z.dimension ≤ topologicalKrullDim U :=
    flat_pullback_component_dimension_le_from_chart f V Z hZ T t htE htS U p hpE hpS
  exact ⟨T, U, g, hTnoeth, hUnoeth, hPure, hTdim, hUdim⟩

end HodgeAtoms.Stack

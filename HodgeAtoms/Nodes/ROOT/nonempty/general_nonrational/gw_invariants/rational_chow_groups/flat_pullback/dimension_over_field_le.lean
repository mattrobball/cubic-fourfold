module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_dimension_le
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.FlatInverseImageDeltaDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.space_flat_inverse_image_comparison


@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Upper bound for the dimension of a flat inverse-image component over a field. -/
@[blueprint "dm_stack_flat_pullback_dimension_le"]
theorem flat_pullback_dimension_le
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
    Z.dimension ≤ WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) := by
  obtain ⟨D, U, T, sU, sT, hU, hT, g, hbase, hflat, hrel, V', C, hδV, hZdim, _hcharts⟩ :=
    spaceFlatInverseImageComparison K hX hY f hf n hn k V hV hk Z hZ
  have hlib := Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.deltaDimension_preimageComponent_of_isFlat
    D sU hU sT hT hbase n hflat hrel V' C
  rw [hδV] at hlib
  rw [hlib] at hZdim
  exact le_of_eq hZdim

end HodgeAtoms.Stack

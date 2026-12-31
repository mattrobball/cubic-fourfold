module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Constructible
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.descent_exists_codim_one
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An open `O` of the point space of `Y` that contains a generic point of the support of every
dimension-`k` integral closed substack is nonempty and dense (the point space of the integral
`Y` is irreducible), and a stack `V` whose point map has image exactly `O` has a point and hits
a generic point of every dimension-`k` integral closed substack of `Y`. -/
@[blueprint "birational_alg_space.codimension_one_open.descent_dense"]
theorem birational_algSpace_codimension_one_open_descentDense
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    {Y : StackOver (Spec (.of K))}
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (hDim : YW.dimension = ((k + 1).toNat : WithBot ℕ∞))
    (O : Set (dmFiniteTypeProperStacks.points Y.X))
    (hO : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y.X) O)
    (hGen : ∀ (E : IntegralClosedSubstack Y),
      E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      ∃ y ∈ O, @IsGenericPoint (dmFiniteTypeProperStacks.points Y.X)
        (dmFiniteTypeProperStacks.pointsTopology Y.X) y (Set.range E.W.pointsMap))
    (V : StackOver (Spec (.of K))) (j : StackOver.Hom V Y)
    (hRange : Set.range (HodgeAtoms.Stack.stackPointsMap j.left) = O) :
    Nonempty (StackPoints V.X) ∧
    @DenseRange (dmFiniteTypeProperStacks.points Y.X)
      (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (dmFiniteTypeProperStacks.points V.X)
      (HodgeAtoms.Stack.stackPointsMap j.left) ∧
    ∀ (E : IntegralClosedSubstack Y),
      E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      ∃ v : StackPoints V.X,
        @IsGenericPoint (dmFiniteTypeProperStacks.points Y.X)
          (dmFiniteTypeProperStacks.pointsTopology Y.X)
          (HodgeAtoms.Stack.stackPointsMap j.left v) (Set.range E.W.pointsMap) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points YW.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology YW.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hE_hit : ∀ (E : IntegralClosedSubstack Y),
      E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      ∃ v : StackPoints V.X,
        @IsGenericPoint (dmFiniteTypeProperStacks.points Y.X)
          (dmFiniteTypeProperStacks.pointsTopology Y.X)
          (HodgeAtoms.Stack.stackPointsMap j.left v) (Set.range E.W.pointsMap) := by
    intro E hE
    obtain ⟨y, hyO, hgen⟩ := hGen E hE
    have hmem : y ∈ Set.range (HodgeAtoms.Stack.stackPointsMap j.left) := by
      rw [hRange]
      exact hyO
    obtain ⟨v, hv⟩ := hmem
    exact ⟨v, hv.symm ▸ hgen⟩
  have hle : k.toNat ≤ (k + 1).toNat := by omega
  obtain ⟨E₀, hE₀⟩ :=
    birational_algSpace_codimension_one_open_descentExistsCodimOne (k + 1).toNat k.toNat hle
      YW hYW hDim
  obtain ⟨v₀, _⟩ := hE_hit E₀ hE₀
  have hV_ne : Nonempty (StackPoints V.X) := ⟨v₀⟩
  have hsurjYW : Function.Surjective YW.W.pointsMap := by
    intro q
    refine Quot.inductionOn q fun a => ?_
    have hmem : YW.W.objects.prop ⟨op a.S⟩ a.x := by rw [hYW]; trivial
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hmem⟩⟩, rfl⟩
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points YW.W.toStack) := YW.irreducible
  have hIrrY : IrreducibleSpace (dmFiniteTypeProperStacks.points Y.X) :=
    hsurjYW.irreducibleSpace YW.W.pointsMap_embedding.continuous
  have hRange_open : IsOpen (Set.range (HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) j.left)) := by
    have hRange' : Set.range (HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) j.left) = O := hRange
    rw [hRange']
    exact hO
  have hDense : DenseRange (HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) j.left) := by
    rw [DenseRange, dense_iff_inter_open]
    intro O hO hOne
    have hRne : (Set.range (HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) j.left)).Nonempty :=
      ⟨HodgeAtoms.Stack.stackPointsMap j.left v₀, v₀, rfl⟩
    obtain ⟨y, -, hyO, hyR⟩ :=
      hIrrY.isPreirreducible_univ O
        (Set.range (HodgeAtoms.Stack.stackPointsMap (X := V.X) (Y := Y.X) j.left))
        hO hRange_open (by simpa using hOne) (by simpa using hRne)
    exact ⟨y, hyO, hyR⟩
  exact ⟨hV_ne, hDense, hE_hit⟩

end HodgeAtoms.Stack

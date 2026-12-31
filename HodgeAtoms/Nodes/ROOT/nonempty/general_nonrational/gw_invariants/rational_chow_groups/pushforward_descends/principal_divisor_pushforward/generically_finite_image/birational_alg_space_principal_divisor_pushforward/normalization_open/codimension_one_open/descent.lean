module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.descent_open_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.descent_open_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.descent_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.descent_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Descend an etale-local isomorphism locus to a representable open immersion of stacks. -/
@[blueprint "birational_alg_space.codimension_one_open.descent"]
theorem birational_algSpace_codimension_one_open_descent
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    {X Y : StackOver (Spec (.of K))}
    (XW : IntegralClosedSubstack X) (hXW : XW.W.objects.prop = ⊤)
    (YW : IntegralClosedSubstack Y) (hYW : YW.W.objects.prop = ⊤)
    (hDim : YW.dimension = ((k + 1).toNat : WithBot ℕ∞))
    (p : StackOver.Hom X Y)
    (n : ℕ) {U U' : Fin n → Scheme.{u}}
    {a : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) Y.X}
    {q : ∀ i, StackInGroupoids.Hom (schemeStack (U' i)) X.X}
    {h : ∀ i, U' i ⟶ U i}
    {W : ∀ i, (U i).Opens}
    (ha_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (a i))
    (hCover : ∀ y : StackPoints Y.X,
      ∃ i : Fin n, ∃ z : U i, StackPoints.ofScheme (a i) z = y)
    (hCart : ∀ i, HodgeAtoms.Stack.IsTwoCartesian (q i)
      (HodgeAtoms.schemeStackMap (h i)) p.left (a i))
    (hW_iso : ∀ i, IsIso ((h i) ∣_ (W i)))
    (hlift : ∀ (E : IntegralClosedSubstack Y),
      E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
      ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
        IsGenericPoint (StackPoints.ofScheme (a i) z) (Set.range E.W.pointsMap)) :
    ∃ (V : StackOver (Spec (.of K))) (j : StackOver.Hom V Y),
      representableOpenImmersion _ _ j.left ∧
      Nonempty (StackPoints V.X) ∧
      @DenseRange (dmFiniteTypeProperStacks.points Y.X)
        (dmFiniteTypeProperStacks.pointsTopology Y.X)
        (dmFiniteTypeProperStacks.points V.X) (HodgeAtoms.Stack.stackPointsMap j.left) ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (z : T),
        HodgeAtoms.Stack.stackPointsMap j.left (StackPoints.ofScheme t z) =
          StackPoints.ofScheme (t.vcomp j.left) z) ∧
      TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (StackOver.twoFibreProductSnd p j).left ∧
      ∀ (E : IntegralClosedSubstack Y),
        E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        ∃ v : StackPoints V.X,
          @IsGenericPoint (dmFiniteTypeProperStacks.points Y.X)
            (dmFiniteTypeProperStacks.pointsTopology Y.X)
            (HodgeAtoms.Stack.stackPointsMap j.left v) (Set.range E.W.pointsMap) := by
  obtain ⟨hOpen, hRetro⟩ :=
    birational_algSpace_codimension_one_open_descentOpenLocus
      Y ⟨YW.isDeligneMumford, YW.isSeparated, YW.isFiniteType⟩ n
      (a := a) (W := W) ha_etale hCover
  obtain ⟨V, j, hRep, hCompat, hRange⟩ :=
    birational_algSpace_codimension_one_open_descentOpenSubstack YW hYW
      {y : dmFiniteTypeProperStacks.points Y.X |
        ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
          StackPoints.ofScheme (a i) z = y}
      hOpen hRetro
  obtain ⟨hNE, hDense, hGeneric⟩ :=
    birational_algSpace_codimension_one_open_descentDense
      k hk YW hYW hDim
      {y : dmFiniteTypeProperStacks.points Y.X |
        ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
          StackPoints.ofScheme (a i) z = y}
      hOpen
      (fun E hE => by
        obtain ⟨i, z, hzW, hgen⟩ := hlift E hE
        refine ⟨StackPoints.ofScheme (a i) z, ⟨i, z, hzW, rfl⟩, ?_⟩
        exact hgen)
      V j hRange
  refine ⟨V, j, hRep, hNE, hDense, hCompat, ?_, hGeneric⟩
  exact birational_algSpace_codimension_one_open_descentFiberwiseEquiv
    k hk XW hXW YW hYW hDim p (n := n) (U := U) (U' := U') (a := a)
    (q := q) (h := h) (W := W) ha_etale hCover hCart hW_iso hlift V j hRep hRange

end HodgeAtoms.Stack

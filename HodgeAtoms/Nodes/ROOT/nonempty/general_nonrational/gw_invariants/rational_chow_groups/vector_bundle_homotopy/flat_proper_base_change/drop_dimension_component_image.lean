module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_substack_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.reduced_image_in_base_change_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import Mathlib.AlgebraicGeometry.Properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import Mathlib.Data.Int.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

@[blueprint "stack_flat_proper_base_change_drop_dimension_component_image"]
theorem flatProperBaseChangeComponentImageDimensionDrop {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left) (hg'n : IsPureRelativeDimensionDMStacks g'.left n)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hDrop : (Classical.choose (reducedImageFactorization hX hY p hp W)).dimension ≠
      W.dimension) :
    ∀ Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g),
      IsInverseImageComponent g' W Z →
      (Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z)).dimension ≠
          WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) := by
  intro Z hZ
  let V := Classical.choose (reducedImageFactorization hX hY p hp W)
  let T := Classical.choose (reducedImageFactorization hX' hY'
    (StackOver.twoFibreProductSnd p g) hp' Z)
  intro hT
  -- T is contained in the inverse image of V under g
  have hTV : IsContainedInInverseImage g.left V.W T.W :=
    reducedImageInBaseChangeInverseImage hX hY hY' p hp g g' hg'proj hX' hp' W Z hZ.1
  -- dimension bound: dim V ≤ k, and ≠ k, hence < k
  have hVle : V.dimension ≤ WithBot.some (Int.toNat k : ℕ∞) := by
    obtain ⟨_hWp, _hVp, factor, hfact, _he, hdense⟩ :=
      Classical.choose_spec (reducedImageFactorization hX hY p hp W)
    have := image_dimension_le W V factor hfact hdense
    rw [hW] at this
    exact this
  have hVneBot : V.dimension ≠ ⊥ := by
    have hdim := integralClosedSubstack_points_dimension Y V
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    haveI hne : Nonempty (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible.toNonempty
    haveI hIrr : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
    have hIrrUniv : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points V.W.toStack)) :=
      IrreducibleSpace.isIrreducible_univ _
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds
        (dmFiniteTypeProperStacks.points V.W.toStack)) :=
      ⟨⟨Set.univ, hIrrUniv, isClosed_univ⟩⟩
    rw [← hdim]
    intro hbot
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (dmFiniteTypeProperStacks.points V.W.toStack) :=
      Order.krullDim_nonneg
    rw [hbot] at h0
    simp at h0
  -- choose an integer k₀ with V.dimension = some (Int.toNat k₀)
  obtain ⟨d_enat, hd_enat⟩ := WithBot.ne_bot_iff_exists.mp hVneBot
  have hd_le : d_enat ≤ (Int.toNat k : ℕ∞) := by
    rw [← hd_enat] at hVle
    exact WithBot.coe_le_coe.mp hVle
  have hd_ne_top : d_enat ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd_le
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hd_ne_top
  have hd_le_k : d ≤ Int.toNat k := Nat.cast_le.mp hd_le
  have hVk : V.dimension = WithBot.some (Int.toNat ((d : ℤ)) : ℕ∞) := by
    rw [Int.toNat_natCast]
    exact hd_enat.symm
  have hk₀ : 0 ≤ (d : ℤ) := Int.natCast_nonneg _
  have hTle : T.dimension ≤ WithBot.some (Int.toNat ((d : ℤ) + (n : ℤ)) : ℕ∞) :=
    flatPullbackSubstackDimensionLe K hY' hY g hg n hgn (d : ℤ) V hVk hk₀ T hTV
  -- d < k forces dim V + n < k + n, contradicting T.dimension = k + n
  have hnat_d : Int.toNat ((d : ℤ)) = d := Int.toNat_natCast d
  have hdne : d ≠ Int.toNat k := by
    intro h
    apply hDrop
    rw [hVk, hW, hnat_d, h]
  have hlt : Int.toNat ((d : ℤ) + (n : ℤ)) < Int.toNat (k + (n : ℤ)) := by
    have hdk : d < Int.toNat k := lt_of_le_of_ne hd_le_k hdne
    omega
  rw [hT] at hTle
  exact absurd hTle (not_le.mpr (WithBot.coe_lt_coe.mpr (by exact_mod_cast hlt)))

end HodgeAtoms.Stack

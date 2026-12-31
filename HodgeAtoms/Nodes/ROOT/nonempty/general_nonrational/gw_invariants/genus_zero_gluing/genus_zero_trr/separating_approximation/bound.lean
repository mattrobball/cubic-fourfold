module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The dimensions of the integral closed substacks of a stack over `M` with fibres of dimension at most `n` are
bounded by `n` plus a number depending only on `M`. -/
theorem exists_dimension_bound {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M) :
    ∃ D : ℕ, ∀ (Z : StackOver S₀) (f : StackOver.Hom Z M) (n : ℕ), IsFibreDimensionLE f n →
      ∀ W : IntegralSubstack.IntegralClosedSubstack Z, W.dimension ≤ WithBot.some ((D + n : ℕ) : ℕ∞) := by
  obtain ⟨U, p, hU, hft, he, hs⟩ := exists_affine_etale_atlas M hM.1 hM.2.2
  have hfin := topologicalKrullDim_ne_top_of_locallyOfFiniteType U.hom
  obtain ⟨D, hD⟩ : ∃ D : ℕ, topologicalKrullDim U.left ≤ WithBot.some (D : ℕ∞) := by
    generalize topologicalKrullDim U.left = d at hfin ⊢
    cases d using WithBot.recBotCoe with
    | bot => exact ⟨0, bot_le⟩
    | coe d =>
      have hd : d ≠ ⊤ := fun h => hfin (by rw [h]; rfl)
      exact ⟨d.toNat, le_of_eq (congrArg WithBot.some (ENat.natCast_toNat hd).symm)⟩
  refine ⟨D, ?_⟩
  intro Z f n hf W
  by_cases hw : W.dimension = ⊥
  · exact hw.le.trans bot_le
  obtain ⟨V, v, a, hv, hrel, hcart⟩ := (isFibreDimensionLE_iff f n).mp hf U.left p.left
  have hae := isRepresentableWith_fst_of_isTwoCartesian hcart he
  have has := isRepresentableWith_fst_of_isTwoCartesian hcart hs
  obtain ⟨B, j, hj, e, -, -⟩ :=
    IntegralSubstack.exists_closed_atlas_genericPoint Z W hw V a hae has
  obtain ⟨q, hqe, hqs⟩ := IntegralSubstack.closed_chart_atlas Z W.W V a hae has B e
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  calc
    W.dimension = topologicalKrullDim B := (W.dimension_eq_atlas B q hqe hqs).symm
    _ ≤ topologicalKrullDim V := hj.isClosedEmbedding.isInducing.topologicalKrullDim_le
    _ ≤ topologicalKrullDim U.left + ((n : ℕ∞) : WithBot ℕ∞) :=
      topologicalKrullDim_le_add_of_relativeDimensionLE v
    _ ≤ WithBot.some (D : ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞) := add_le_add_left hD _
    _ = WithBot.some ((D + n : ℕ) : ℕ∞) := by rw [Nat.cast_add]; rfl

end HodgeAtoms.Stack

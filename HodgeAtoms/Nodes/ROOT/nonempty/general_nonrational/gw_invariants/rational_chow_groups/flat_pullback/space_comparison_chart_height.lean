module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.space_comparison_atlas_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point_height
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.Topology.Sober

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The height of the chart point over the generic point of `Z` is the dimension of `Z`. -/
@[blueprint "dm_stack_space_comparison_chart_height"]
theorem space_comparison_chart_height
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (f : StackOver.Hom X Y) (n : ℕ) (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (Z : IntegralClosedSubstack X) (hZ : IsContainedInInverseImage f.left V.W Z.W)
    (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (U : Scheme.{u}) (hUnoeth : IsLocallyNoetherian U)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left
        (t.vcomp (V.W.inclusionOver Y).left)))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
          (t.vcomp (V.W.inclusionOver Y).left))))))
    (u0 : U) (hu0gen : u0 ∈ genericPoints U)
    (A : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack A) Z.W.toStack) (z : A)
    (hzgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack A q z) Set.univ)
    (hzX : dmFiniteTypeProperStacks.pointOfScheme X.X A
        (q.vcomp (Z.W.inclusionOver X).left) z =
      dmFiniteTypeProperStacks.pointOfScheme X.X U
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (t.vcomp (V.W.inclusionOver Y).left))) u0) :
    (Order.height u0 : WithBot ℕ∞) = Z.dimension ∧ Order.height u0 ≠ ⊤ := by
  obtain ⟨r, hrE, hrS, hrX⟩ := space_comparison_atlas_projection f V t htE htS p hpE hpS
  obtain ⟨Zchart, i, hi, _, qZ, hqZE, hqZS, _, _, hlift⟩ :=
    closed_substack_etale_pullback f V Z hZ U r hrE hrS
  obtain ⟨z₀, hz₀⟩ := hlift u0 ⟨A, q, z, hzgen, hzX.trans (hrX u0).symm⟩
  let g : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
    (Y := yoneda.obj T) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
      (t.vcomp (V.W.inclusionOver Y).left))))
  have : IsLocallyNoetherian U := hUnoeth
  have : PureRelativeDimension n g := hpure
  have hUbound := topologicalKrullDim_le_add_of_relativeDimensionLE (d := n) g
  rw [V.dimension_eq_atlas T t htE htS, hV] at hUbound
  have hEmb : Topology.IsClosedEmbedding i.base := by
    have : AlgebraicGeometry.IsClosedImmersion i := hi
    exact AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i
  have hZle : Z.dimension ≤ topologicalKrullDim U := by
    rw [← Z.dimension_eq_atlas Zchart qZ hqZE hqZS]
    exact hEmb.isEmbedding.isInducing.topologicalKrullDim_le
  have hZbound : Z.dimension ≤ WithBot.some ((Int.toNat k : ℕ∞) + (n : ℕ∞)) :=
    hZle.trans hUbound
  have hz₀gen : z₀ ∈ genericPoints Zchart := by
    rw [TauCeti.mem_genericPoints_iff]
    intro w hw
    apply hEmb.injective
    rw [hz₀]
    apply TauCeti.mem_genericPoints_iff.mp hu0gen
    rw [← hz₀]
    exact hw.map hEmb.continuous
  have hd : ∃ d : ℕ, Z.dimension = (d : WithBot ℕ∞) := by
    have hnotbot : Z.dimension ≠ ⊥ := by
      intro he
      have hh := TauCeti.height_le_topologicalKrullDim z₀
      rw [Z.dimension_eq_atlas Zchart qZ hqZE hqZS, he] at hh
      simp at hh
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hnotbot
    have hmle : m ≤ (Int.toNat k : ℕ∞) + (n : ℕ∞) :=
      WithBot.coe_le_coe.mp (hm.symm ▸ hZbound)
    have hmtop : m ≠ ⊤ := ne_of_lt (hmle.trans_lt (by simp))
    refine ⟨m.toNat, ?_⟩
    change Z.dimension = ((m.toNat : ℕ∞) : WithBot ℕ∞)
    rw [← hm, ENat.natCast_toNat hmtop]
  obtain ⟨d, hd⟩ := hd
  have hh := atlas_generic_point_height K Z d hd Zchart qZ hqZE hqZS z₀ hz₀gen
  rw [← hEmb.height_apply_eq_height, hz₀] at hh
  exact ⟨by rw [hh, hd]; rfl, by simp [hh]⟩

end HodgeAtoms.Stack

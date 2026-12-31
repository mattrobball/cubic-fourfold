module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_atlas_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_maximal_substacks_finite

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every closed substack has an atlas-independent fundamental cycle in each degree. -/
@[blueprint "dm_closed_substack_fundamental_cycle_exists_unique"]
theorem closedSubstackFundamentalCycle_existsUnique {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (d : ℤ) :
    ∃! α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d,
      IsClosedSubstackFundamentalCycle X hX W d α := by
  classical
  have key : ∀ Z : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d},
      (Z.1.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X,
        Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W) →
      ∃ m : ℚ,
        (∃ (A : Scheme.{u}) (_ : IsLocallyNoetherian A)
          (p : StackInGroupoids.Hom (schemeStack A) W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p ∧
          ∃ a : A, a ∈ genericPoints A ∧
            ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack) (x : T),
              @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
                (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x) Set.univ ∧
              dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.1.W.inclusionOver X).left) x =
                dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (W.inclusionOver X).left) a) ∧
        ∀ (A' : Scheme.{u}) (hA' : IsLocallyNoetherian A')
          (p' : StackInGroupoids.Hom (schemeStack A') W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) p' →
          IsRepresentableWith (HoldsViaSome @Surjective) p' →
          ∀ (a' : A'), a' ∈ genericPoints A' →
          (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack) (x : T),
            @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
              (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x) Set.univ ∧
            dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.1.W.inclusionOver X).left) x =
              dmFiniteTypeProperStacks.pointOfScheme X.X A' (p'.vcomp (W.inclusionOver X).left) a') →
          ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A' hA') a' : ℚ) = m := by
    intro Z hM
    obtain ⟨A, hA, p, hpe, hps, a, ha, hT⟩ :=
      closedSubstack_witnessAtlas_exists hX W Z.1 hM.1 hM.2
    refine ⟨((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ),
      ⟨A, hA, p, hpe, hps, a, ha, hT⟩, ?_⟩
    intro A' hA' p' hpe' hps' a' ha' hT'
    exact closedSubstack_atlasLength_unique hX W Z.1 A' hA' p' hpe' hps' a' ha' hT'
      A hA p hpe hps a ha hT
  have hsupp : {Z : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}
      | (if h : (Z.1.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X,
            Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W)
          then (key Z h).choose else 0) ≠ 0}.Finite := by
    apply Set.Finite.subset
      ((closedSubstack_maximalSubstacks_finite hX W d).preimage Subtype.coe_injective.injOn)
    rintro Z hZ
    by_cases hM : (Z.1.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X,
      Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W)
    · exact ⟨Z.2.2, Z.2.1, hM.1, hM.2⟩
    · exact absurd (dite_eq_right hM) hZ
  have hα : IsClosedSubstackFundamentalCycle X hX W d
      (Finsupp.ofSupportFinite (fun Z => if h : (Z.1.W ≤ W ∧
        ∀ Y : IntegralClosedSubstack X, Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W)
          then (key Z h).choose else 0) hsupp) := by
    intro Z
    constructor
    · intro hM
      refine ⟨(key Z hM).choose_spec.1, ?_⟩
      intro A' hA' p' a' hpe' hps' hLie'
      obtain ⟨ha', hT⟩ := hLie'
      show (if h : (Z.1.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X,
            Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W) then (key Z h).choose else 0) =
        ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A' hA') a' : ℚ)
      rw [dite_eq_left hM]
      exact ((key Z hM).choose_spec.2 A' hA' p' hpe' hps' a' ha' hT).symm
    · intro hM
      show (if h : (Z.1.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X,
            Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W) then (key Z h).choose else 0) = 0
      exact dite_eq_right hM
  refine ⟨Finsupp.ofSupportFinite (fun Z => if h : (Z.1.W ≤ W ∧
    ∀ Y : IntegralClosedSubstack X, Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W)
      then (key Z h).choose else 0) hsupp, hα, ?_⟩
  intro β hβ
  ext Z
  by_cases hZ : Z.1.W ≤ W ∧
    ∀ Y : IntegralSubstack.IntegralClosedSubstack X, Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W
  · obtain ⟨A, hA, p, het, hsurj, a, ha⟩ := ((hα Z).1 hZ).1
    exact (((hβ Z).1 hZ).2 A hA p a het hsurj ha).trans
      ((((hα Z).1 hZ).2 A hA p a het hsurj ha).symm)
  · exact ((hβ Z).2 hZ).trans (((hα Z).2 hZ).symm)

end HodgeAtoms.Stack

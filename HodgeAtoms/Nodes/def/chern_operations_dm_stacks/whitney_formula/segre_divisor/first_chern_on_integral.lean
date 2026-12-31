module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_difference_support
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.line_complement_iso
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.pushforward_into_closed
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_of_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism of finite locally free modules gives an isomorphism of their étale modules. -/
theorem stackFiniteLocallyFree_toEtale_nonempty_iso {Y : StackInGroupoids.{u}}
    {M N : StackFiniteLocallyFreeModule Y} (e : M.carrier ≅ N.carrier) :
    Nonempty (stackFiniteLocallyFree_toEtale M ≅ stackFiniteLocallyFree_toEtale N) :=
  ⟨{ hom := stackFiniteLocallyFree_toEtaleMap e.hom
     inv := stackFiniteLocallyFree_toEtaleMap e.inv
     hom_inv_id := by
      rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.hom_inv_id,
        stackFiniteLocallyFree_toEtaleMap_id]
     inv_hom_id := by
      rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.inv_hom_id,
        stackFiniteLocallyFree_toEtaleMap_id] }⟩

/-- The first Chern operation of a rank-one module on a pushed-forward class is the pushforward
of the first Chern operation of the pulled-back module. -/
theorem firstChernChowOperation_pushforward_toEtale {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (B : StackFiniteLocallyFreeModule Y.X)
    [hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    [hB' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left B))]
    (m : ℤ) (α : rationalChowGroup X.X m) :
    firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale B) m
        (chowProperPushforward K m hX hY p hp α) =
      chowProperPushforward K (m - 1) hX hY p hp
        (firstChernChowOperation X hX
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left B)) m α) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_pullback_iso p.left hY.1 hX.1 B
  have hinv := isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1
    (stackFiniteLocallyFree_toEtale B) hB
  have h := firstChow_properPushforward hX hY p hp (stackFiniteLocallyFree_toEtale B) m α
  exact h.trans (congrArg (chowProperPushforward K (m - 1) hX hY p hp)
    (LinearMap.congr_fun (@firstChernChowOperation_iso K _ X hX _ _ hinv hB' e m) α))

/-- If two rank-one modules are isomorphic on the open complement of a closed substack `T`, then
the difference of their first Chern operations on a class is represented by a cycle pushed
forward from `T`. -/
theorem firstChernChowOperation_sub_toEtale {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (T : ClosedSubstack X.X) (A B : StackFiniteLocallyFreeModule X.X)
    [hA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale A)]
    [hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (e : Nonempty ((stackFiniteLocallyFree_pullback (T.openComplement X).2.left A).carrier ≅
      (stackFiniteLocallyFree_pullback (T.openComplement X).2.left B).carrier))
    (m : ℤ) (γ : rationalChowGroup X.X m) :
    ∃ (hZ : IsDeligneMumford (T.toStackOver X).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (T.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (T.toStackOver X))
      (hi : IsProperMorphismDMStacks hZ hX (T.inclusionOver X))
      (z : rationalCycleGroupDMStack (T.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 (m - 1)),
      firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale B) m γ -
          firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale A) m γ =
        (rationalChowQuotientComparison X hX (m - 1)).exists.choose
          (Submodule.Quotient.mk
            (cyclePushforward hZ hX (T.inclusionOver X) hi (m - 1) z)) := by
  apply firstChernChowOperation_sub_eq_pushforward
  obtain ⟨e⟩ := e
  obtain ⟨a⟩ := stackFiniteLocallyFree_toEtale_pullback_iso (T.openComplement X).2.left hX.1
    (chowLocalizationOpenGood X T hX).1 A
  obtain ⟨b⟩ := stackFiniteLocallyFree_toEtale_pullback_iso (T.openComplement X).2.left hX.1
    (chowLocalizationOpenGood X T hX).1 B
  obtain ⟨c⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e
  exact ⟨b ≪≫ c.symm ≪≫ a.symm⟩

/-- Let `φ : A ⟶ B` be a map of rank-one modules and let the closed substack `T` contain every
field-valued point at which `φ` vanishes. On the class of an integral closed substack `Z`, the
operations `c₁(B)` and `c₁(A)` differ by a combination of integral closed substacks that lie in
both `T` and `Z`. -/
theorem firstChernChowOperation_sub_on_integral {K : Type u} [Field K]
    (P : StackOver (Spec (CommRingCat.of K)))
    (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    {A B : StackFiniteLocallyFreeModule P.X}
    (hA : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = 1)
    (hB : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    [iA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale A)]
    [iB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (φ : A.carrier ⟶ B.carrier) (T : ClosedSubstack P.X)
    (hT : ∀ (F : Type u) [Field F]
      (x : P.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      stackFiniteLocallyFree_pullbackHom φ ⟨Spec (CommRingCat.of F), x⟩ = 0 →
        T.objects.prop ⟨op (Spec (CommRingCat.of F))⟩ x)
    (m : ℤ) (Z : {W : IntegralClosedSubstack P //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) :
    ∃ z ∈ Submodule.span ℚ
      {c : rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2 (m - 1) |
        ∃ V : {W : IntegralClosedSubstack P //
          W.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1},
          (∀ C ∈ ({T, Z.1.W} : Set (ClosedSubstack P.X)), V.1.W ≤ C) ∧ c = Finsupp.single V 1},
      firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale B) m
          ((rationalChowQuotientComparison P hP m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z 1))) -
        firstChernChowOperation P hP (stackFiniteLocallyFree_toEtale A) m
          ((rationalChowQuotientComparison P hP m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z 1))) =
        (rationalChowQuotientComparison P hP (m - 1)).exists.choose (Submodule.Quotient.mk z) := by
  obtain ⟨hQ, hU, hj, hjf, hjd, -, -⟩ := chowLocalizationSequence P Z.1.W hP
  let Q := Z.1.W.toStackOver P
  let j := Z.1.W.inclusionOver P
  obtain ⟨w, hw⟩ := chowLocalizationKernelClosedPreimageOfContained P Z.1.W hP hQ hU hj hjf hjd m Z
    le_rfl
  let β := (rationalChowQuotientComparison Q hQ m).exists.choose
    (Submodule.Quotient.mk (Finsupp.single w 1))
  have hβ : chowProperPushforward K m hQ hP j hj β =
      (rationalChowQuotientComparison P hP m).exists.choose
        (Submodule.Quotient.mk (Finsupp.single Z 1)) :=
    (chowProperPushforward_cycleClass hQ hP j hj m _).trans
      (congrArg (fun c => (rationalChowQuotientComparison P hP m).exists.choose
        (Submodule.Quotient.mk c)) hw)
  have hAQ : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback j.left A).pullback x).rank t = 1 := fun x t =>
    hA ((Pseudofunctor.CoGrothendieck.map j.left).obj x) t
  have hBQ : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback j.left B).pullback x).rank t = 1 := fun x t =>
    hB ((Pseudofunctor.CoGrothendieck.map j.left).obj x) t
  have iA := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hQ.1 (stackFiniteLocallyFree_pullback j.left A) 1 hAQ)
  have iB := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hQ.1 (stackFiniteLocallyFree_pullback j.left B) 1 hBQ)
  let TQ : ClosedSubstack Q.X := T.inverseImage j.left
  have he := stackFiniteLocallyFree_iso_on_openComplement Q TQ hAQ hBQ
    (stackFiniteLocallyFree_pullbackMap j.left φ) (fun F _ x hx => by
      exact (ClosedSubstack.mem_inverseImage_iff T j.left _ x).2 (hT F _
        ((stackFiniteLocallyFree_pullbackHom_pullbackMap j.left φ
          ⟨Spec (CommRingCat.of F), x⟩).symm.trans hx)))
  obtain ⟨hTQ, hi, z, hz⟩ := @firstChernChowOperation_sub_toEtale K _ Q hQ TQ
    (stackFiniteLocallyFree_pullback j.left A) (stackFiniteLocallyFree_pullback j.left B)
    iA iB he m β
  have hij : IsProperMorphismDMStacks hTQ hP
      (show (TQ.toStackOver Q).toOver ⟶ P.toOver from TQ.inclusionOver Q ≫ j) :=
    dmStackProperComposition hTQ hQ hP (TQ.inclusionOver Q) j hi hj
  refine ⟨cyclePushforward hTQ hP
    (show (TQ.toStackOver Q).toOver ⟶ P.toOver from TQ.inclusionOver Q ≫ j) hij (m - 1) z, ?_, ?_⟩
  · apply cyclePushforward_mem_span_of_mapsInto_closed
    intro C hC A' x
    rcases hC with rfl | hC
    · exact (ClosedSubstack.mem_inverseImage_iff C j.left A' x.1).1 x.2
    · rw [Set.mem_singleton_iff] at hC
      rw [hC]
      exact x.1.2
  · have hcomp := (properCyclePushforwardFunctoriality (TQ.toStackOver Q) hTQ (m - 1)).2 Q P hQ hP
      (TQ.inclusionOver Q) j hi hj hij
    rw [← hβ, firstChernChowOperation_pushforward_toEtale hQ hP j hj B m β,
      firstChernChowOperation_pushforward_toEtale hQ hP j hj A m β, ← map_sub, hz,
      chowProperPushforward_cycleClass, hcomp]
    rfl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_id
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_normalized_divisor_eq_zero_of_dim_ne
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For an invertible sheaf `F` and nonzero rational section `s` on an integral closed substack `W`
of a separated finite-type Deligne–Mumford stack `Y` over a field `K`, any two normalizations
`a₁, a₂` of `W` produce the same proper pushforward in `Z_d(Y)_ℚ` of the degree-`d` section
divisor `firstChernNormalizedDivisor` of the pullback of `s`. -/
@[blueprint "section_divisor_pushforward_normalization_indep"]
theorem sectionDivisor_pushforward_normalization_indep
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (a₁ a₂ : normalizationDatum Y W)
    (d : ℤ) :
    cyclePushforward
        ⟨a₁.sourceWhole.isDeligneMumford, a₁.sourceWhole.isSeparated, a₁.sourceWhole.isFiniteType⟩
        hY
        (show a₁.source.toOver ⟶ Y.toOver from a₁.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        (normalization_pushforward_proper Y W a₁)
        d
        (firstChernNormalizedDivisor Y W hWDM F hFInv s hs a₁ d) =
      cyclePushforward
        ⟨a₂.sourceWhole.isDeligneMumford, a₂.sourceWhole.isSeparated, a₂.sourceWhole.isFiniteType⟩
        hY
        (show a₂.source.toOver ⟶ Y.toOver from a₂.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        (normalization_pushforward_proper Y W a₂)
        d
        (firstChernNormalizedDivisor Y W hWDM F hFInv s hs a₂ d) := by
  by_cases hd0 : 0 ≤ d
  swap
  · have h0 : ∀ a : normalizationDatum Y W,
        firstChernNormalizedDivisor Y W hWDM F hFInv s hs a d = 0 := by
      intro a
      ext ⟨D, hD⟩
      exact absurd hD.2 hd0
    rw [h0 a₁, h0 a₂, map_zero, map_zero]
  by_cases hdim : W.dimension = WithBot.some (Int.toNat (d + 1) : ℕ∞)
  swap
  · rw [firstChernNormalizedDivisor_eq_zero_of_dim_ne Y W hWDM F hFInv s hs a₁ d hd0 hdim,
      firstChernNormalizedDivisor_eq_zero_of_dim_ne Y W hWDM F hFInv s hs a₂ d hd0 hdim,
      map_zero, map_zero]
  · -- Main case: `W` has dimension `d + 1`. Apply generically-finite pushforward
    -- compatibility along the identity of `Y`, with `factor` the identity of `W`.
    have hm : 0 ≤ d + 1 := by omega
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf W.W.toStack.toSchPseudofunctor) F := hFInv
    let factor : StackOver.Hom (W.W.toStackOver Y) (W.W.toStackOver Y) :=
      𝟙 (W.W.toStackOver Y).toOver
    let φ : StackInGroupoids.Hom W.W.toStack W.W.toStack := factor.left
    have hfactor : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties Y W)
        (closedSubstack_inherits_stack_properties Y W) factor :=
      dmStackProperIdentity _ _
    have hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶
            W.W.toStack.toSchPseudofunctor from factor.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (W.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (W.W.inclusionOver Y).left) ≫
          (show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            ((𝟙 Y.toOver : StackOver.Hom Y Y).left))) :=
      ⟨(λ_ _).trans (ρ_ _).symm⟩
    have hdense : @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩)} := by
      intro y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      have hmem : (Quot.mk _ a : dmFiniteTypeProperStacks.points W.W.toStack) ∈
          {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points W.W.toStack from
              Quot.mk _ ⟨b.S, b.isSpecOfField,
                (factor.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x⟩)} := ⟨a, rfl⟩
      exact @subset_closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _ _ hmem
    have hid : HasCoarseDegree W W factor 1 := by
      show HasCoarseDegree W W (𝟙 (W.W.toStackOver Y).toOver) 1
      unfold HasCoarseDegree
      refine ⟨(selectedCoarseDenseAffineOpen Y W).2.2.1, (selectedCoarseDenseAffineOpen Y W).2.2.1,
        𝟙 _, (selectedCoarseDenseAffineOpen_properties Y W).2.2,
        (selectedCoarseDenseAffineOpen_properties Y W).2.2, inferInstance,
        𝟙 _, (selectedCoarseDenseAffineOpen Y W).2.2.2.1, (selectedCoarseDenseAffineOpen Y W).2.2.2.1,
        ?_, ?_, (selectedCoarseDenseAffineOpen_properties Y W).1,
        (selectedCoarseDenseAffineOpen_properties Y W).2.1,
        (selectedCoarseDenseAffineOpen_properties Y W).1,
        (selectedCoarseDenseAffineOpen_properties Y W).2.1,
        (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.2.2.2,
        (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen Y W).2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
      · refine Function.Surjective.denseRange fun x => ⟨x, ?_⟩
        exact pointsMap_id _ x
      · exact ⟨(Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ (Pseudofunctor.ofPresheafMapId.{u + 1} _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm).hom.as⟩
      · simp
      · have htmp := (selectedCoarseDenseAffineOpen_properties Y W).2.2
        rw [Scheme.Hom.functionFieldMap_id]
        exact Module.finrank_self _
    have hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) id :=
      @continuous_id _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
    have hfPtsEq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (x : T),
        id (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t φ) x := by
      intro T t x
      rfl
    have hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (id ⁻¹' A) := by
      intro A _ hA
      simpa using hA
    have hsPull := dominant_rationalSectionPullback_ne_zero W W hWDM hWDM φ F id
      hfPts hfPtsEq hPullDense s hs
    have hidY := dmStackProperIdentity Y hY
    have hgen := sectionDivisor_pullback_generically_finite hY hY (𝟙 Y.toOver) hidY
      (d + 1) W hdim hm W hdim factor hfactor hcomm hdense 1 hid F hFInv hWDM hWDM φ rfl
      id hfPts hfPtsEq hPullDense s hs hsPull a₁ a₂
    have hdd : d + 1 - 1 = d := by ring
    rw [hdd] at hgen
    have hidpush : cyclePushforward hY hY (𝟙 Y.toOver) hidY d = LinearMap.id :=
      (properCyclePushforwardFunctoriality Y hY d).1 hidY
    rw [hidpush] at hgen
    simp only [LinearMap.id_apply] at hgen
    have hchild : firstChernNormalizedDivisor Y W hWDM
          (rationalSectionPullbackTarget φ hWDM hWDM F)
          (isInvertible_rationalSectionPullbackTarget φ hWDM hWDM F hFInv)
          (rationalSectionPullback φ hWDM hWDM F id hfPts hfPtsEq hPullDense s)
          hsPull a₁ d =
        firstChernNormalizedDivisor Y W hWDM F hFInv s hs a₁ d :=
      sectionDivisor_pullback_id Y W hWDM F hFInv s hs φ rfl id hfPts hfPtsEq
        hPullDense hsPull a₁ d
    rw [hchild] at hgen
    have hepos : (genericStabilizerOrder Y W : ℚ) ≠ 0 := by
      have hpos := genericStabilizerOrder_pos Y W
      exact_mod_cast hpos.ne'
    simp only [Nat.cast_one, one_mul, div_self hepos, one_smul] at hgen
    exact hgen

end HodgeAtoms.Stack

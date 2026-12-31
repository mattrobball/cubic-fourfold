module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_equality_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_equality_length

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step 2 of `flat_pullback_normalized_divisor_fiber_cycle_cartier`: given proper lifts
`h_Z : source(N_Z) → X'` compatible over `X` with the normalization maps, the flat
pullback of `[D]` along the first projection equals the sum over `Z` of `m_Z` times
the sum over `E` over `D` of `ram_Z(E)` times the pushforward of `[E]` along `h_Z`. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_equality"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_equality
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (N : ∀ Z : C, normalizationDatum X Z.1)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (hlen : ∀ Z, HasFlatPullbackLength f W Z.1 (m Z))
      (φ : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
      (hPull : ∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z))
      (hVal : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)))
      (D : IW)
      (hFin : ∀ Z : C,
        Finite {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D})
      (hQ : IsDeligneMumford
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
      (hf' : IsFlatMorphismDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left)
      (hn' : IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left n)
      (hZ : ∀ Z : C, StackOver.Hom (N Z).source
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
        (hhZ : ∀ Z : C, IsProperMorphismDMStacks
          ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
            (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z))
        (hcompat : ∀ Z : C, Nonempty
          (((show (N Z).source.X.toSchPseudofunctor ⟶
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor from (hZ Z).left) ≫
            (show (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).left)) ≅
            (((show (N Z).source.X.toSchPseudofunctor ⟶
                (Z.1.W.toStackOver X).X.toSchPseudofunctor from ((N Z).nu).left) ≫
              (show (Z.1.W.toStackOver X).X.toSchPseudofunctor ⟶
                X.X.toSchPseudofunctor from (ClosedSubstack.inclusionOver X Z.1.W).left)) ≫
              (𝟙 X.X.toSchPseudofunctor)))),
        (flatPullbackCycleMap hQ
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f) hf' n hn'
          (flat_pullback_dimension_over_field K hQ
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              f) hf' n hn') k) (Finsupp.single D 1) =
          ∑ Z : C, m Z •
            letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := hFin Z
            letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := Fintype.ofFinite _
            ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D},
              (ram Z E.1 : ℚ) •
                cyclePushforward
                  ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                    (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
                  (k + (n : ℤ)) (Finsupp.single E.1 1) := by
  classical
  intro C IW N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn' hZ hhZ hcompat
  set hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩ with hhS
  have hDim : ∀ Z : IntegralClosedSubstack
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f),
      IsInverseImageComponent
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
        D.1 Z →
      Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) :=
    fun Z hZc => flat_pullback_dimension_over_field K hQ hS _ hf' n hn' k D.1
      D.2.1 D.2.2 Z hZc
  haveI : Finite {Z : IntegralClosedSubstack
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f) //
      IsInverseImageComponent
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
        D.1 Z} :=
    inverse_image_components_finite hQ hS _ hf' D.1
  haveI : Fintype {Z : IntegralClosedSubstack
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f) //
      IsInverseImageComponent
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
        D.1 Z} := Fintype.ofFinite _
  have hLHS : (flatPullbackCycleMap hQ hS
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
        hf' n hn' (flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k)
      (Finsupp.single D 1) =
      ∑ U : {Z : IntegralClosedSubstack
            (StackOver.twoFibreProduct
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f) //
          IsInverseImageComponent
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
            D.1 Z},
        Finsupp.single ⟨U.1, hDim U.1 U.2, add_nonneg D.2.2 (Int.natCast_nonneg n)⟩
          (Classical.choose (inverse_image_length_exists hQ hS _
            D.1 U.1 U.2)) := by
    have h1 : (flatPullbackCycleMap hQ hS
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
          hf' n hn' (flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k)
        (Finsupp.single D 1) =
        flatPullbackBasisCycle hQ hS
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
          hf' n hn' k D.1 D.2.1 D.2.2
          ((flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k D.1 D.2.1 D.2.2) := by
      rw [show flatPullbackCycleMap hQ hS
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
            hf' n hn' (flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k =
          Finsupp.linearCombination ℚ (fun V => flatPullbackBasisCycle hQ hS
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
            hf' n hn' k V.1 V.2.1 V.2.2
            ((flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k V.1 V.2.1
              V.2.2)) from rfl,
        Finsupp.linearCombination_single, one_smul]
    rw [h1]
    unfold flatPullbackBasisCycle
    dsimp only
    apply Finset.sum_congr
    · ext x
      simp
    · intro U _
      rfl
  have hsupp : ∀ (T : {T : IntegralClosedSubstack
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f) //
        T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
      ¬ IsInverseImageComponent
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
        D.1 T.1 →
      ∀ (Z : C)
        (E : {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D}),
        (cyclePushforward
          ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
            (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
          (k + (n : ℤ)) (Finsupp.single E.1 1)) T = 0 :=
    fun T hT => flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_support
      K hX hY f hf n hn k hk W hW ν N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn'
      hZ hhZ hcompat T hT
  ext T
  by_cases hT : IsInverseImageComponent
      (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
      D.1 T.1
  · have hlenT := flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length
      K hX hY f hf n hn k hk W hW ν N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn'
      hZ hhZ hcompat T hT
    have hcoeff : (flatPullbackCycleMap hQ hS
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
          hf' n hn' (flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k)
        (Finsupp.single D 1) T =
        Classical.choose (inverse_image_length_exists hQ hS
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
          D.1 T.1 hT) := by
      rw [hLHS, Finsupp.finsetSum_apply,
        Finset.sum_eq_single_of_mem ⟨T.1, hT⟩ (Finset.mem_univ _)]
      · have hidx : (⟨T.1, hDim T.1 hT, add_nonneg D.2.2 (Int.natCast_nonneg n)⟩ :
            {T : IntegralClosedSubstack
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f) //
              T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧
                0 ≤ k + (n : ℤ)}) = T := Subtype.ext rfl
        rw [hidx, Finsupp.single_eq_same]
      · intro U _ hU
        rw [Finsupp.single_apply, if_neg]
        intro hEq
        apply hU
        apply Subtype.ext
        exact congrArg (fun s => s.1) hEq
    rw [hcoeff]
    refine hlenT.trans ?_
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rfl
  · have hcoeff : (flatPullbackCycleMap hQ hS
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
          hf' n hn' (flat_pullback_dimension_over_field K hQ hS _ hf' n hn') k)
        (Finsupp.single D 1) T = 0 := by
      rw [hLHS, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro U _
      rw [Finsupp.single_apply, if_neg]
      intro hEq
      exact hT ((congrArg Subtype.val hEq) ▸ U.2)
    rw [hcoeff]
    simp [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hsupp T hT]

end HodgeAtoms.Stack


module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_valuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.dim_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.assemble_ge
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Invertibility of an iterated rational-section pullback target. -/
private theorem isInvertible_rationalSectionPullbackTarget_comp
    {A B C' : StackInGroupoids.{u}} (ψ : StackInGroupoids.Hom A B)
    (φ : StackInGroupoids.Hom B C')
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC' : IsDeligneMumford C')
    (F' : SheafOfModules.{u + 1} (structureSheaf C'.toSchPseudofunctor))
    (hF' : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf C'.toSchPseudofunctor) F') :
    TauCeti.SheafOfModules.IsInvertible (R := structureSheaf A.toSchPseudofunctor)
      (rationalSectionPullbackTarget ψ hA hB (rationalSectionPullbackTarget φ hB hC' F')) :=
  isInvertible_rationalSectionPullbackTarget ψ hA hB _
    (isInvertible_rationalSectionPullbackTarget φ hB hC' F' hF')


/-- The section-order coefficients of the pulled-back section on the normalization
source of `W`. -/
private noncomputable def owOf
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) (k : ℤ) :
    {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℤ :=
  fun D => @IntegralSubstack.sectionOrder _ _ _ _ Y W ν
          _
          (isInvertible_rationalSectionPullbackTarget ν.nu.left
            ν.sourceWhole.isDeligneMumford hWDM F hF)
          (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
            (points_map_continuous_existsUnique ν.nu.left).choose
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
            (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
              (points_map_continuous_existsUnique ν.nu.left).choose
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s)
          (normalization_rationalSectionPullback_ne_zero Y W ν hWDM F
            (points_map_continuous_existsUnique ν.nu.left).choose
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
            (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
              (points_map_continuous_existsUnique ν.nu.left).choose
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense)
            s hs) D.1

/-- `firstChernNormalizedDivisor` evaluates to the cast of `owOf`. -/
private theorem firstChernNormalizedDivisor_eq_owOf
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) (k : ℤ)
    (D : {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    firstChernNormalizedDivisor Y W hWDM F hF s hs ν k D =
      (owOf Y W hWDM F hF s hs ν k D : ℚ) :=
  coeff_firstChernNormalizedDivisor Y W hWDM F hF s hs ν k D

/-- The section-order coefficient function of the pulled-back section exists, namely
`owOf`. -/
private theorem exists_ow
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) (k : ℤ) :
    ∃ ow : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℤ,
      ∀ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        ow D = @IntegralSubstack.sectionOrder _ _ _ _ Y W ν
          _
          (isInvertible_rationalSectionPullbackTarget ν.nu.left
            ν.sourceWhole.isDeligneMumford hWDM F hF)
          (rationalSectionPullback ν.nu.left ν.sourceWhole.isDeligneMumford hWDM F
            (points_map_continuous_existsUnique ν.nu.left).choose
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
            (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
              (points_map_continuous_existsUnique ν.nu.left).choose
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense) s)
          (normalization_rationalSectionPullback_ne_zero Y W ν hWDM F
            (points_map_continuous_existsUnique ν.nu.left).choose
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
            (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2
            (fun A hOpen hDense => normalization_points_dense_preimage Y W ν
              (points_map_continuous_existsUnique ν.nu.left).choose
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.1
              (points_map_continuous_existsUnique ν.nu.left).choose_spec.1.2 A hOpen hDense)
            s hs) D.1 :=
  ⟨owOf Y W hWDM F hF s hs ν k, fun _ => rfl⟩

/-- The pulled-back sections on the normalization sources of the components. -/
private noncomputable def tZOf
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (_ν : normalizationDatum Y W)
    (C : Type (u + 1)) (Zι : C → IntegralClosedSubstack X)
    (NZ : ∀ Z : C, normalizationDatum X (Zι Z))
    (φ : ∀ Z : C, StackOver.Hom ((Zι Z).W.toStackOver X) (W.W.toStackOver Y))
    (sZ : ∀ Z : C, rationalSection (Zι Z).W.toStack
      (rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F)) :
    ∀ Z : C, rationalSection (NZ Z).source.X (rationalSectionPullbackTarget (NZ Z).nu.left (NZ Z).sourceWhole.isDeligneMumford
        (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford
        (rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F)) :=
  fun Z => rationalSectionPullback (NZ Z).nu.left (NZ Z).sourceWhole.isDeligneMumford
    (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford
    (rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F)
    (points_map_continuous_existsUnique (NZ Z).nu.left).choose
      (points_map_continuous_existsUnique (NZ Z).nu.left).choose_spec.1.1
      (points_map_continuous_existsUnique (NZ Z).nu.left).choose_spec.1.2
      (fun A hOpen hDense => normalization_points_dense_preimage X (Zι Z) (NZ Z)
        (points_map_continuous_existsUnique (NZ Z).nu.left).choose
        (points_map_continuous_existsUnique (NZ Z).nu.left).choose_spec.1.1
        (points_map_continuous_existsUnique (NZ Z).nu.left).choose_spec.1.2
        A hOpen hDense) (sZ Z)

/-- The pulled-back sections on the normalization sources are nonzero. -/
private theorem htZOf
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (ν : normalizationDatum Y W)
    (C : Type (u + 1)) (Zι : C → IntegralClosedSubstack X)
    (NZ : ∀ Z : C, normalizationDatum X (Zι Z))
    (φ : ∀ Z : C, StackOver.Hom ((Zι Z).W.toStackOver X) (W.W.toStackOver Y))
    (sZ : ∀ Z : C, rationalSection (Zι Z).W.toStack
      (rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F))
    (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection (Zι Z).W.toStack _) :
    ∀ Z : C, tZOf X Y W hWDM F ν C Zι NZ φ sZ Z ≠
      zeroRationalSection (NZ Z).source.X _ := by
  intro Z
  unfold tZOf
  apply normalization_rationalSectionPullback_ne_zero
  exact hsZ Z

/-- The section-order coefficients of the pulled-back sections on the normalization
sources of the inverse-image components. -/
private noncomputable def ozOf
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (ν : normalizationDatum Y W)
    (C : Type (u + 1)) (Zι : C → IntegralClosedSubstack X)
    (NZ : ∀ Z : C, normalizationDatum X (Zι Z))
    (φ : ∀ Z : C, StackOver.Hom ((Zι Z).W.toStackOver X) (W.W.toStackOver Y))
    (sZ : ∀ Z : C, rationalSection (Zι Z).W.toStack
      (rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F))
    (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection (Zι Z).W.toStack _)
    (k : ℤ) (n : ℕ) :
    ∀ Z : C, {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ :=
  fun Z E => @IntegralSubstack.sectionOrder _ _ _ _ X (Zι Z) (NZ Z) _
    (isInvertible_rationalSectionPullbackTarget_comp (NZ Z).nu.left (φ Z).left
      (NZ Z).sourceWhole.isDeligneMumford
      (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F hF)
    (tZOf X Y W hWDM F ν C Zι NZ φ sZ Z)
    (htZOf X Y W hWDM F ν C Zι NZ φ sZ hsZ Z) E.1

/-- The section-order coefficient functions of the pulled-back sections exist, namely
`ozOf`. -/
private theorem exists_oz
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (ν : normalizationDatum Y W)
    (C : Type (u + 1)) (Zι : C → IntegralClosedSubstack X)
    (NZ : ∀ Z : C, normalizationDatum X (Zι Z))
    (φ : ∀ Z : C, StackOver.Hom ((Zι Z).W.toStackOver X) (W.W.toStackOver Y))
    (sZ : ∀ Z : C, rationalSection (Zι Z).W.toStack
      (rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F))
    (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection (Zι Z).W.toStack _)
    (k : ℤ) (n : ℕ) :
    ∃ oz : ∀ Z : C, {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ,
      ∀ (Z : C) (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        oz Z E = @IntegralSubstack.sectionOrder _ _ _ _ X (Zι Z) (NZ Z) _
          (isInvertible_rationalSectionPullbackTarget_comp (NZ Z).nu.left (φ Z).left
            (NZ Z).sourceWhole.isDeligneMumford
            (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford hWDM F hF)
          (tZOf X Y W hWDM F ν C Zι NZ φ sZ Z)
          (htZOf X Y W hWDM F ν C Zι NZ φ sZ hsZ Z) E.1 :=
  ⟨ozOf X Y W hWDM F hF ν C Zι NZ φ sZ hsZ k n, fun _ _ => rfl⟩

/-- For `0 ≤ k`, the function-field pullbacks, divisor classifications and ramification
indices for all inverse-image components, with the divisorial-order dichotomy. -/
private theorem assemble_ge
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk0 : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (NZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      normalizationDatum X Z.1)
    (hd : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥) :
    ∃ (φff : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
        substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (ram : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ),
      (∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φff Z)) ∧
      (∀ (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z})
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) = 0) ∧
        (∀ D : {D : IntegralClosedSubstack ν.source //
            D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) := by
  classical
  have : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}, IsIntegral (selectedCoarseDenseAffineOpen X Z.1).2.2.1 :=
    fun Z => (selectedCoarseDenseAffineOpen_properties X Z.1).2.2
  have : IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W).2.2
  have hsib : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}, ∃ (φZ : substackFunctionField Y W →+* substackFunctionField X Z.1)
      (imgZ : {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (ramZ : {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℕ),
      (∃ (fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
        (c : (selectedCoarseDenseAffineOpen X Z.1).1 ⟶ (selectedCoarseDenseAffineOpen Y W).1)
        (U : Scheme.{u}) (i : U ⟶ (selectedCoarseDenseAffineOpen X Z.1).2.2.1)
        (j : U ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen X Z.1).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (fZ.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left)) ∧
        yoneda.map i ≫ (selectedCoarseDenseAffineOpen X Z.1).2.2.2.1 ≫ c.left.hom =
          yoneda.map j ≫ (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        ∀ [IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φZ x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) ∧
      (∀ E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)},
        (imgZ E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map φZ.toMonoidHom u)) = 0) ∧
        (∀ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, imgZ E = some D →
          ramZ E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map φZ.toMonoidHom u)) =
            (ramZ E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) :=
    fun Z => flat_pullback_normalized_divisor_local_orders K hX hY g hg n hn k hk0 W hW ν
      Z.1 Z.2 (NZ Z) (hd Z)
  let φff : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      substackFunctionField Y W →+* substackFunctionField X Z.1 :=
    fun Z => Classical.choose (hsib Z)
  let img : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
      Option {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} :=
    fun Z => Classical.choose (Classical.choose_spec (hsib Z))
  let ram : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
      ℕ :=
    fun Z => Classical.choose (Classical.choose_spec (Classical.choose_spec (hsib Z)))
  have hspec : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      (∃ (fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
        (c : (selectedCoarseDenseAffineOpen X Z.1).1 ⟶ (selectedCoarseDenseAffineOpen Y W).1)
        (U : Scheme.{u}) (i : U ⟶ (selectedCoarseDenseAffineOpen X Z.1).2.2.1)
        (j : U ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen X Z.1).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (fZ.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left)) ∧
        yoneda.map i ≫ (selectedCoarseDenseAffineOpen X Z.1).2.2.2.1 ≫ c.left.hom =
          yoneda.map j ≫ (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        ∀ [IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) ((φff Z) x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) ∧
      (∀ E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)},
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) = 0) ∧
        (∀ D : {D : IntegralClosedSubstack ν.source //
            D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) :=
    fun Z => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsib Z)))
  let hchartZ := fun Z => (hspec Z).1
  let himg := fun Z => (hspec Z).2
  refine ⟨φff, img, ram, ?_, himg⟩
  intro Z
  obtain ⟨fZ', c, U, i, j, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ := hchartZ Z
  exact ⟨fZ', hm1, by
    rw [substackFunctionFieldPullback_def]
    exact ⟨c, U, i, j, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩⟩

/-- For every field `K`, the function-field pullbacks for all inverse-image components,
realized by morphisms over `g` on coarse dense affine opens. -/
private theorem assemble_neg
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (W : IntegralClosedSubstack Y) :
    ∃ φff : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
        substackFunctionField Y W →+* substackFunctionField X Z.1,
      ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φff Z) := by
  classical
  have : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}, IsIntegral (selectedCoarseDenseAffineOpen X Z.1).2.2.1 :=
    fun Z => (selectedCoarseDenseAffineOpen_properties X Z.1).2.2
  have : IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W).2.2
  have hchart : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      ∃ φZ : substackFunctionField Y W →+* substackFunctionField X Z.1,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ φZ := by
    intro Z
    obtain ⟨φZ, fZ, c, U, i, j, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ :=
      flat_pullback_normalized_divisor_local_orders_chart K hX hY g hg W Z.1 Z.2
    refine ⟨φZ, fZ, hm1, ?_⟩
    rw [substackFunctionFieldPullback_def]
    exact ⟨c, U, i, j, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩
  exact ⟨fun Z => (hchart Z).choose, fun Z => (hchart Z).choose_spec⟩

/-- There exists an integer coefficient function giving the coefficients of
`firstChernNormalizedDivisor` (namely `owOf`). -/
private theorem exists_ow_coeff
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) (k : ℤ) :
    ∃ ow : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℤ,
      ∀ D, firstChernNormalizedDivisor Y W hWDM F hF s hs ν k D = (ow D : ℚ) :=
  ⟨owOf Y W hWDM F hF s hs ν k,
   fun D => firstChernNormalizedDivisor_eq_owOf Y W hWDM F hF s hs ν k D⟩

/-- For a family of inverse-image components and pulled-back sections, there exist
integer coefficient functions giving the coefficients of `firstChernNormalizedDivisor`
for `W` and for every component `Z`. -/
private theorem exists_ow_oz_coeff
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) (k : ℤ) (n : ℕ)
    (C : Type (u + 1)) (Zι : C → IntegralClosedSubstack X)
    (NZ : ∀ Z : C, normalizationDatum X (Zι Z))
    (PZ : ∀ Z : C, SheafOfModules.{u + 1} (structureSheaf (Zι Z).W.toStack.toSchPseudofunctor))
    (hPZ : ∀ Z : C, TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (Zι Z).W.toStack.toSchPseudofunctor) (PZ Z))
    (sZ : ∀ Z : C, rationalSection (Zι Z).W.toStack (PZ Z))
    (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection (Zι Z).W.toStack (PZ Z)) :
    ∃ (ow : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℤ)
      (oz : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ),
      (∀ D, firstChernNormalizedDivisor Y W hWDM F hF s hs ν k D = (ow D : ℚ)) ∧
      (∀ (Z : C) (E),
        firstChernNormalizedDivisor X (Zι Z)
          (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford
          (PZ Z) (hPZ Z) (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E = (oz Z E : ℚ)) := by
  have h1 := exists_ow_coeff Y W hWDM F hF s hs ν k
  have h2 : ∀ Z : C, ∃ ozZ : {E : IntegralClosedSubstack (NZ Z).source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ,
      ∀ E, firstChernNormalizedDivisor X (Zι Z)
        (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford
        (PZ Z) (hPZ Z) (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E = (ozZ E : ℚ) := fun Z =>
    exists_ow_coeff X (Zι Z) (wholeIntegralClosedSubstack X (Zι Z)).isDeligneMumford
      (PZ Z) (hPZ Z) (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ))
  exact ⟨h1.choose, fun Z => (h2 Z).choose, h1.choose_spec, fun Z => (h2 Z).choose_spec⟩

/-- In the `k = -1` case, every normalized section-divisor coefficient of the pulled-back
section vanishes. -/
private theorem clause4_neg_of_dim_zero
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (Z : IntegralClosedSubstack X) (W : IntegralClosedSubstack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (hW0 : W.dimension = ((0 : ℕ) : WithBot ℕ∞))
    (NZ : normalizationDatum X Z) (d : ℤ)
    (φ : StackInGroupoids.Hom Z.W.toStack W.W.toStack)
    (f : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
    (hpoints : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      f (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (f ⁻¹' A))
    (hZDM : IsDeligneMumford Z.W.toStack) (hWDM : IsDeligneMumford W.W.toStack)
    (sZ : let PZ := rationalSectionPullbackTarget φ hZDM hWDM F
      rationalSection Z.W.toStack PZ)
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense s)
    (E : {E : IntegralClosedSubstack NZ.source //
      E.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) :
    firstChernNormalizedDivisor X Z hZDM
      (let PZ := rationalSectionPullbackTarget φ hZDM hWDM F; PZ)
      (isInvertible_rationalSectionPullbackTarget φ hZDM hWDM F hF)
      sZ hsZ NZ d E = ((0 : ℤ) : ℚ) := by
  let PZ := rationalSectionPullbackTarget φ hZDM hWDM F
  let hPZ := isInvertible_rationalSectionPullbackTarget φ hZDM hWDM F hF
  have hsPull : (rationalSectionPullback φ hZDM hWDM F f hf hpoints hdense s :
      rationalSection Z.W.toStack PZ) ≠ zeroRationalSection Z.W.toStack PZ :=
    ne_of_eq_of_ne hsZpull.symm hsZ
  have hcongr := firstChernNormalizedDivisor_congr_section X Z hZDM PZ hPZ hPZ
    hsZ hsPull hsZpull NZ d E
  have h0 := oz_eq_zero_of_dim_zero K Z W F hF hZDM hWDM hW0 φ f hf hpoints hdense s hs hsPull
    NZ d E
  rw [Int.cast_zero]
  exact hcongr.trans h0

section
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing

/-- Local order computation for one inverse-image component: the function-field
pullback, the horizontal/vertical classification with ramification indices (with the
usual divisorial order dichotomy), and the coefficients of the normalized section
divisors of `s` and of its pullbacks, satisfying the same dichotomy. -/
@[blueprint "section_divisor_flat_pullback_local_orders"]
theorem sectionDivisor_flatPullback_localOrders
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk : -1 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}
    letI : Finite C := inverse_image_components_finite hX hY g hg W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (NZ : ∀ Z : C, normalizationDatum X Z.1)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (φ : ∀ Z : C, StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
      (hcomm : ∀ Z : C, Nonempty
        (((show Z.1.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
            (φ Z).left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
      (f : ∀ Z : C, dmFiniteTypeProperStacks.points Z.1.W.toStack →
          dmFiniteTypeProperStacks.points W.W.toStack)
      (hf : ∀ Z : C, @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (f Z))
      (hpoints : ∀ (Z : C) (S : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack S) Z.1.W.toStack) (x : S),
        f Z (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack S t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
            (Pseudofunctor.StrongTrans.vcomp t (φ Z).left) x)
      (hdense : ∀ (Z : C) (A : Set (dmFiniteTypeProperStacks.points W.W.toStack)),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack) ((f Z) ⁻¹' A))
      (sZ : ∀ Z : C,
        let PZ := rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        rationalSection Z.1.W.toStack PZ)
      (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection Z.1.W.toStack _)
      (hsZpull : ∀ Z : C, sZ Z =
        rationalSectionPullback (φ Z).left
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F
          (f Z) (hf Z) (hpoints Z) (hdense Z) s),
    ∃ (φff : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
      (ow : IW → ℤ)
      (oz : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ),
      (∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φff Z)) ∧
      (∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) ∧
      (∀ D : IW,
        firstChernNormalizedDivisor Y W
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k D =
          (ow D : ℚ)) ∧
      (∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        firstChernNormalizedDivisor X Z.1
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (let PZ := rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F
            PZ)
            (isInvertible_rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
            (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E =
          (oz Z E : ℚ)) ∧
      (∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none → oz Z E = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧ oz Z E = (ram Z E : ℤ) * ow D)) := by
  classical
  intro C IW NZ hd φ hcomm f hf hpoints hdense sZ hsZ hsZpull
  rcases exists_ow_coeff Y W (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k
    with ⟨ow, h3⟩
  by_cases hk0 : 0 ≤ k
  · have h4_ex : ∀ Z : C, ∃ ozZ : {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ,
        ∀ E, firstChernNormalizedDivisor X Z.1
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (let PZ := rationalSectionPullbackTarget (φ Z).left
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F
          PZ)
          (isInvertible_rationalSectionPullbackTarget (φ Z).left
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
          (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E = (ozZ E : ℚ) := fun Z => by
      let PZ := rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      exact exists_ow_coeff X Z.1 (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        PZ (isInvertible_rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
        (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ))
    rcases assemble_ge_with_oz K hX hY g hg n hn k hk0 W hW F hF s hs ν ow h3 NZ hd φ hcomm
        f hf hpoints hdense sZ hsZ hsZpull (fun Z => (h4_ex Z).choose)
        (fun Z => (h4_ex Z).choose_spec) with ⟨φff, img, ram, hPull, hVal, hOz⟩
    exact ⟨φff, img, ram, ow, fun Z => (h4_ex Z).choose, hPull, hVal, h3,
      fun Z => (h4_ex Z).choose_spec, hOz⟩
  · rcases assemble_neg K hX hY g hg W with ⟨φff, hPull⟩
    have hW0 : W.dimension = ((0 : ℕ) : WithBot ℕ∞) := by
      have hk_eq : k = -1 := by omega
      simpa [hk_eq] using hW
    have h4_neg : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        firstChernNormalizedDivisor X Z.1
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (let PZ := rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F
            PZ)
            (isInvertible_rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
            (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E =
          ((0 : ℤ) : ℚ) := by
      intro Z E
      refine clause4_neg_of_dim_zero K Z.1 W F hF s hs hW0 (NZ Z) (k + (n : ℤ))
        (φ Z).left (f Z) (hf Z) (hpoints Z) (hdense Z)
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford
        (sZ Z) (hsZ Z) ?_ E
      exact hsZpull Z
    refine ⟨φff, fun _ _ => none, fun _ _ => 0, ow, fun _ _ => 0, hPull,
      fun Z E => ⟨fun _ u => by
        have hk_eq : k = -1 := by omega
        obtain ⟨fZ, _, hPullZ⟩ := hPull Z
        have hE' : E.1.dimension =
            if 0 ≤ (-1 : ℤ) + (n : ℤ) then (((-1 : ℤ) + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥ := by
          rw [ite_eq_left (by omega)]
          simpa [hk_eq] using E.2.1
        have hd' : Z.1.dimension =
            if 0 ≤ (-1 : ℤ) + (n : ℤ) + 1 then (((-1 : ℤ) + (n : ℤ) + 1).toNat : WithBot ℕ∞)
            else ⊥ := by simpa [hk_eq] using hd Z
        have := divisorialOrder_pullback_eq_zero_of_dim_zero K W hW0 Z.1 n hd' (NZ Z) E.1 hE'
          (by omega) fZ (φff Z) hPullZ u
        subst hk_eq
        exact this, fun D hD => by simp at hD⟩,
      h3, h4_neg, fun _ _ => ⟨fun _ => rfl, fun _ hD => by simp at hD⟩⟩
end
end HodgeAtoms.Stack

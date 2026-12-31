module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Assembly step: given the divisor classification, ramification indices, the
coefficients of the normalized section divisors and their local order formulae, and
the per-divisor fiber cycle identities, the flat pullback of the pushed normalized
section divisor is the generic-length-weighted sum over the reduced components. -/
@[blueprint "section_divisor_flat_pullback_equality"]
theorem sectionDivisor_flatPullback_equality
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (W : IntegralClosedSubstack Y)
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
      (φ : ∀ Z : C, StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
      (sZ : ∀ Z : C,
        let PZ := rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        rationalSection Z.1.W.toStack PZ)
      (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection Z.1.W.toStack _)
      (coeff : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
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
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ)
      (hcoeffW : ∀ D : IW,
        firstChernNormalizedDivisor Y W
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k D =
          (ow D : ℚ))
      (hcoeffZ : ∀ (Z : C)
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
          (oz Z E : ℚ))
      (hOrd : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none → oz Z E = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧ oz Z E = (ram Z E : ℤ) * ow D))
      (hFin : ∀ (D : IW) (Z : C),
        Finite {E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D})
      (hFiber : ∀ D : IW,
        (flatPullbackCycleMap hX hY g hg n hn
          (flat_pullback_dimension_over_field K hX hY g hg n hn) k)
          (cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hY
            (show ν.source.toOver ⟶ Y.toOver from
              ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W ν)
            k (Finsupp.single D 1)) =
          ∑ Z : C, coeff Z •
            letI : Finite {E : {E : IntegralClosedSubstack (NZ Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := hFin D Z
            letI : Fintype {E : {E : IntegralClosedSubstack (NZ Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := Fintype.ofFinite _
            ∑ E : {E : {E : IntegralClosedSubstack (NZ Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D},
              (ram Z E.1 : ℚ) •
                cyclePushforward
                  ⟨(NZ Z).sourceWhole.isDeligneMumford, (NZ Z).sourceWhole.isSeparated,
                    (NZ Z).sourceWhole.isFiniteType⟩ hX
                  (show (NZ Z).source.toOver ⟶ X.toOver from
                    (NZ Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
                  (normalization_pushforward_proper X Z.1 (NZ Z))
                  (k + (n : ℤ)) (Finsupp.single E.1 1)),
      (flatPullbackCycleMap hX hY g hg n hn
        (flat_pullback_dimension_over_field K hX hY g hg n hn) k)
        (cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ hY
          (show ν.source.toOver ⟶ Y.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          (normalization_pushforward_proper Y W ν)
          k (firstChernNormalizedDivisor Y W
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k)) =
        ∑ Z : C, coeff Z • cyclePushforward
          ⟨(NZ Z).sourceWhole.isDeligneMumford, (NZ Z).sourceWhole.isSeparated,
            (NZ Z).sourceWhole.isFiniteType⟩ hX
          (show (NZ Z).source.toOver ⟶ X.toOver from
            (NZ Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
          (normalization_pushforward_proper X Z.1 (NZ Z))
          (k + (n : ℤ)) (firstChernNormalizedDivisor X Z.1
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (let PZ := rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F
            PZ)
            (isInvertible_rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
            (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ))) := by
  classical
  intro C IW NZ φ sZ hsZ coeff hd img ram ow oz hcoeffW hcoeffZ hOrd
    hFin hFiber
  letI : ∀ (D : IW) (Z : C),
      Fintype {E : {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
        img Z E = some D} :=
    fun D Z => @Fintype.ofFinite _ (hFin D Z)
  letI : Fintype C :=
    @Fintype.ofFinite C (inverse_image_components_finite hX hY g hg W)
  -- Abstract assembly: expand both divisors over their supports, regroup the
  -- `Z`-divisor by its image in `Option IW` (horizontal terms vanish), apply the
  -- per-divisor fiber identities, and swap the finite sums.
  have assemble : ∀ {C IW : Type (u + 1)} (IZ : C → Type (u + 1))
      (img : ∀ Z, IZ Z → Option IW)
      {M : Type (u + 1)} [AddCommGroup M] [Module ℚ M] [Fintype C]
      [∀ (D : IW) (Z : C), Fintype {E : IZ Z // img Z E = some D}]
      (FPW : (IW →₀ ℚ) →ₗ[ℚ] M) (PZ : ∀ Z, (IZ Z →₀ ℚ) →ₗ[ℚ] M)
      (divW : IW →₀ ℚ) (divZ : ∀ Z, IZ Z →₀ ℚ)
      (ow : IW → ℤ) (oz : ∀ Z, IZ Z → ℤ) (ram : ∀ Z, IZ Z → ℕ) (coeff : C → ℚ)
      (hcoeffW : ∀ D, divW D = (ow D : ℚ))
      (hcoeffZ : ∀ Z E, divZ Z E = (oz Z E : ℚ))
      (hOrd : ∀ Z E, (img Z E = none → oz Z E = 0) ∧
        (∀ D, img Z E = some D → ram Z E ≠ 0 ∧ oz Z E = (ram Z E : ℤ) * ow D))
      (hFiber : ∀ D, FPW (Finsupp.single D 1) =
        ∑ Z, coeff Z • ∑ E : {E : IZ Z // img Z E = some D},
          (ram Z E.1 : ℚ) • PZ Z (Finsupp.single E.1 1)),
      FPW divW = ∑ Z, coeff Z • PZ Z (divZ Z) := by
    intro C IW IZ img M _ _ _ _ FPW PZ divW divZ ow oz ram coeff hcoeffW hcoeffZ
      hOrd hFiber
    classical
    have expandW : divW =
        ∑ D ∈ divW.support, (ow D : ℚ) • Finsupp.single D 1 := by
      calc divW = ∑ D ∈ divW.support, Finsupp.single D (divW D) :=
            (Finsupp.sum_single divW).symm
        _ = ∑ D ∈ divW.support, (ow D : ℚ) • Finsupp.single D 1 := by
            apply Finset.sum_congr rfl
            intro D _
            rw [hcoeffW D, Finsupp.smul_single]
            simp
    have expandZ : ∀ Z, divZ Z =
        ∑ E ∈ (divZ Z).support, (oz Z E : ℚ) • Finsupp.single E 1 := by
      intro Z
      calc divZ Z = ∑ E ∈ (divZ Z).support, Finsupp.single E (divZ Z E) :=
            (Finsupp.sum_single (divZ Z)).symm
        _ = ∑ E ∈ (divZ Z).support, (oz Z E : ℚ) • Finsupp.single E 1 := by
            apply Finset.sum_congr rfl
            intro E _
            rw [hcoeffZ Z E, Finsupp.smul_single]
            simp
    have coeffEq : ∀ (Z : C) (E : IZ Z) (D : IW), img Z E = some D →
        (oz Z E : ℚ) = (ram Z E : ℚ) * (ow D : ℚ) := by
      intro Z E D hp
      have h2 := (hOrd Z E).2 D hp
      have hcast := congrArg (fun z : ℤ => (z : ℚ)) h2.2
      simpa using hcast
    have subtypeSum : ∀ (Z : C) (D : IW) (f : IZ Z → M),
        (∀ E, img Z E = some D → E ∉ (divZ Z).support → f E = 0) →
        (∑ E : {E : IZ Z // img Z E = some D}, f E.1) =
          ∑ E ∈ (divZ Z).support.filter (fun E => img Z E = some D), f E := by
      intro Z D f hf
      let emb : {E : IZ Z // img Z E = some D} ↪ IZ Z :=
        ⟨Subtype.val, fun x y h => Subtype.ext h⟩
      have hsub : (divZ Z).support.filter (fun E => img Z E = some D) ⊆
          Finset.univ.image emb := by
        intro E hE
        rw [Finset.mem_filter] at hE
        exact Finset.mem_image.mpr ⟨⟨E, hE.2⟩, Finset.mem_univ _, rfl⟩
      have hzero : ∀ E ∈ Finset.univ.image emb,
          E ∉ (divZ Z).support.filter (fun E => img Z E = some D) → f E = 0 := by
        intro E hE hnot
        rw [Finset.mem_image] at hE
        obtain ⟨⟨E', hp⟩, -, rfl⟩ := hE
        apply hf E' hp
        intro hsupp
        exact hnot (Finset.mem_filter.mpr ⟨hsupp, hp⟩)
      calc (∑ E : {E : IZ Z // img Z E = some D}, f E.1)
          = ∑ E ∈ Finset.univ.image emb, f E :=
            (Finset.sum_image (s := Finset.univ) (g := emb)
              (f := f) (by intro x _ y _ h; exact Subtype.ext h)).symm
        _ = ∑ E ∈ (divZ Z).support.filter (fun E => img Z E = some D), f E :=
            (Finset.sum_subset hsub hzero).symm
    have hZ : ∀ Z, PZ Z (divZ Z) =
        ∑ D ∈ divW.support, ∑ E : {E : IZ Z // img Z E = some D},
          ((ram Z E.1 : ℚ) * (ow D : ℚ)) • PZ Z (Finsupp.single E.1 1) := by
      intro Z
      have hmaps : ∀ E ∈ (divZ Z).support,
          img Z E ∈ insert none (divW.support.image Option.some) := by
        intro E hE
        rw [Finsupp.mem_support_iff] at hE
        have hoz : oz Z E ≠ 0 := by
          intro h0
          apply hE
          simp [hcoeffZ Z E, h0]
        cases himg : img Z E with
        | none => exact Finset.mem_insert_self _ _
        | some D =>
          have hDne : ow D ≠ 0 := by
            intro h0
            apply hoz
            have h2 := (hOrd Z E).2 D himg
            rw [h2.2, h0, mul_zero]
          have hD : D ∈ divW.support := by
            rw [Finsupp.mem_support_iff, hcoeffW D]
            exact_mod_cast hDne
          exact Finset.mem_insert.mpr (Or.inr
            (Finset.mem_image.mpr ⟨D, hD, rfl⟩))
      calc PZ Z (divZ Z)
          = ∑ E ∈ (divZ Z).support,
              (oz Z E : ℚ) • PZ Z (Finsupp.single E 1) := by
            conv_lhs => rw [expandZ Z]
            rw [map_sum]
            exact Finset.sum_congr rfl (fun E _ => map_smul (PZ Z) _ _)
        _ = ∑ y ∈ insert none (divW.support.image Option.some),
              ∑ E ∈ (divZ Z).support.filter (fun E => img Z E = y),
                (oz Z E : ℚ) • PZ Z (Finsupp.single E 1) :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ = ∑ D ∈ divW.support,
              ∑ E ∈ (divZ Z).support.filter (fun E => img Z E = some D),
                (oz Z E : ℚ) • PZ Z (Finsupp.single E 1) := by
            have hnoneSum : (∑ E ∈ (divZ Z).support.filter
                (fun E => img Z E = none),
                (oz Z E : ℚ) • PZ Z (Finsupp.single E 1)) = 0 := by
              apply Finset.sum_eq_zero
              intro E hE
              rw [Finset.mem_filter] at hE
              have h0 := (hOrd Z E).1 hE.2
              simp [h0]
            have hmem : none ∉ divW.support.image Option.some := by simp
            have hInj : Set.InjOn (Option.some : IW → Option IW)
                (divW.support : Set IW) := by
              intro x _ y _ h
              exact Option.some.inj h
            rw [Finset.sum_insert hmem,
              Finset.sum_image hInj, hnoneSum, zero_add]
        _ = ∑ D ∈ divW.support, ∑ E : {E : IZ Z // img Z E = some D},
              ((ram Z E.1 : ℚ) * (ow D : ℚ)) • PZ Z (Finsupp.single E.1 1) := by
            apply Finset.sum_congr rfl
            intro D _
            have hzero' : ∀ E : IZ Z, img Z E = some D → E ∉ (divZ Z).support →
                ((ram Z E : ℚ) * (ow D : ℚ)) • PZ Z (Finsupp.single E 1) = 0 := by
              intro E hp hnot
              have hoz0 : oz Z E = 0 := by
                have h071 : divZ Z E = 0 := by
                  by_contra hne
                  exact hnot (Finsupp.mem_support_iff.mpr hne)
                rw [hcoeffZ Z E] at h071
                exact_mod_cast h071
              rw [← coeffEq Z E D hp, hoz0]
              simp
            rw [subtypeSum Z D _ hzero']
            apply Finset.sum_congr rfl
            intro E hE
            rw [Finset.mem_filter] at hE
            rw [coeffEq Z E D hE.2]
    calc FPW divW
        = ∑ D ∈ divW.support, (ow D : ℚ) • FPW (Finsupp.single D 1) := by
          conv_lhs => rw [expandW]
          rw [map_sum]
          exact Finset.sum_congr rfl (fun D _ => map_smul FPW _ _)
      _ = ∑ D ∈ divW.support, ∑ Z, ∑ E : {E : IZ Z // img Z E = some D},
            ((ow D : ℚ) * coeff Z * (ram Z E.1 : ℚ)) • PZ Z (Finsupp.single E.1 1) := by
          apply Finset.sum_congr rfl
          intro D _
          rw [hFiber D, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro Z _
          rw [Finset.smul_sum, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro E _
          rw [smul_smul, smul_smul]
      _ = ∑ Z, ∑ D ∈ divW.support, ∑ E : {E : IZ Z // img Z E = some D},
            ((ow D : ℚ) * coeff Z * (ram Z E.1 : ℚ)) • PZ Z (Finsupp.single E.1 1) :=
          Finset.sum_comm
      _ = ∑ Z, coeff Z • PZ Z (divZ Z) := by
          apply Finset.sum_congr rfl
          intro Z _
          rw [hZ Z, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro D _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro E _
          rw [smul_smul]
          congr 1
          ring
  exact assemble
    (fun Z => {E : IntegralClosedSubstack (NZ Z).source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)})
    img
    ((flatPullbackCycleMap hX hY g hg n hn
      (flat_pullback_dimension_over_field K hX hY g hg n hn) k).comp
      (cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ hY
        (show ν.source.toOver ⟶ Y.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        (normalization_pushforward_proper Y W ν) k))
    (fun Z => cyclePushforward
      ⟨(NZ Z).sourceWhole.isDeligneMumford, (NZ Z).sourceWhole.isSeparated,
        (NZ Z).sourceWhole.isFiniteType⟩ hX
      (show (NZ Z).source.toOver ⟶ X.toOver from
        (NZ Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
      (normalization_pushforward_proper X Z.1 (NZ Z)) (k + (n : ℤ)))
    (firstChernNormalizedDivisor Y W
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k)
    (fun Z => firstChernNormalizedDivisor X Z.1
      (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
      (let PZ := rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      PZ)
      (isInvertible_rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
      (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)))
    ow oz ram coeff hcoeffW hcoeffZ hOrd
    (fun D => by rw [LinearMap.comp_apply]; exact hFiber D)

end HodgeAtoms.Stack

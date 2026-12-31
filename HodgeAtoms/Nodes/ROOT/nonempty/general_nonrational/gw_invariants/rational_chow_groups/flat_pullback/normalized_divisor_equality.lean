module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given the divisor classification (horizontal vs. vertical over a divisor of the base
normalization), ramification indices, local divisorial order formulae (zero on horizontal
divisors, ramification-scaled on vertical divisors), and the per-divisor fiber cycle
identities, the flat pullback of the pushed normalized principal divisor assembles to the
generic-length-weighted sum over reduced inverse-image components. -/
@[blueprint "flat_pullback_normalized_divisor_equality"]
theorem flat_pullback_normalized_divisor_equality
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (r : (substackFunctionField Y W)ˣ) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (N : ∀ Z : C, normalizationDatum X Z.1)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (_hlen : ∀ Z, HasFlatPullbackLength f W Z.1 (m Z))
      (s : ∀ Z : C, (substackFunctionField X Z.1)ˣ)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
      (hFin : ∀ (D : IW) (Z : C),
        Finite {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D})
      (_hOrd : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
            (by simpa [E.2.2] using E.2.1) (Additive.ofMul (s Z)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
            (by simpa [E.2.2] using E.2.1) (Additive.ofMul (s Z)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul r)))
      (_hFiber : ∀ D : IW,
        (flatPullbackCycleMap hX hY f hf n hn
          (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
          (cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hY
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W ν)
            k (Finsupp.single D 1)) =
          ∑ Z : C, m Z •
            letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := hFin D Z
            letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := Fintype.ofFinite _
            ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D},
              (ram Z E.1 : ℚ) •
                cyclePushforward
                  ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                    (N Z).sourceWhole.isFiniteType⟩ hX
                  (show (N Z).source.toOver ⟶ X.toOver from
                    (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
                  (normalization_pushforward_proper X Z.1 (N Z))
                  (k + (n : ℤ)) (Finsupp.single E.1 1)),
        (flatPullbackCycleMap hX hY f hf n hn
          (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
          (cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hY
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W ν)
            k (principalDivisor K Y k W hW ν r)) =
          ∑ Z : C, m Z • cyclePushforward
            ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
              (N Z).sourceWhole.isFiniteType⟩ hX
            (show (N Z).source.toOver ⟶ X.toOver from
              (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
            (normalization_pushforward_proper X Z.1 (N Z))
            (k + (n : ℤ)) (principalDivisor K X (k + (n : ℤ)) Z.1 (hd Z) (N Z) (s Z)) := by
  classical
  intro C IW N m hd _hlen s img ram hFin hOrd hFiber
  have _ : Finite C := inverse_image_components_finite hX hY f hf W
  let _ : Fintype C := Fintype.ofFinite C
  let flatMap := flatPullbackCycleMap hX hY f hf n hn
    (flat_pullback_dimension_over_field K hX hY f hf n hn) k
  let pushW := cyclePushforward
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩ hY
    (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
    (normalization_pushforward_proper Y W ν) k
  let pushZ : ∀ Z : C,
      rationalCycleGroupDMStack (N Z).source (N Z).sourceWhole.isDeligneMumford
        (N Z).sourceWhole.isSeparated (N Z).sourceWhole.isFiniteType (k + (n : ℤ)) →ₗ[ℚ]
      rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (k + (n : ℤ)) := fun Z =>
    cyclePushforward
      ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
        (N Z).sourceWhole.isFiniteType⟩ hX
      (show (N Z).source.toOver ⟶ X.toOver from
        (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
      (normalization_pushforward_proper X Z.1 (N Z)) (k + (n : ℤ))
  let divW := principalDivisor K Y k W hW ν r
  let divZ : ∀ Z : C,
      rationalCycleGroupDMStack (N Z).source (N Z).sourceWhole.isDeligneMumford
        (N Z).sourceWhole.isSeparated (N Z).sourceWhole.isFiniteType (k + (n : ℤ)) :=
    fun Z => principalDivisor K X (k + (n : ℤ)) Z.1 (hd Z) (N Z) (s Z)
  have hdivW_apply : ∀ D : IW,
      divW D = (divisorialOrder K Y W k hW ν D.1
        (by simpa [D.2.2] using D.2.1) (Additive.ofMul r) : ℚ) := by
    intro D
    dsimp only [divW, principalDivisor]
    rw [Finsupp.mapRange_apply]
    exact congrArg (fun z : ℤ => (z : ℚ))
      (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor _ _ D)
  have hdivZ_apply : ∀ (Z : C)
      (E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
      divZ Z E = (divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
        (by simpa [E.2.2] using E.2.1) (Additive.ofMul (s Z)) : ℚ) := by
    intro Z E
    dsimp only [divZ, principalDivisor]
    rw [Finsupp.mapRange_apply]
    exact congrArg (fun z : ℤ => (z : ℚ))
      (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor _ _ E)
  have hdivW_eq : divW = ∑ D ∈ divW.support, divW D • Finsupp.single D (1 : ℚ) := by
    calc
      divW = ∑ D ∈ divW.support, Finsupp.single D (divW D) := (Finsupp.sum_single divW).symm
      _ = _ := Finset.sum_congr rfl fun D _ => (Finsupp.smul_single_one D (divW D)).symm
  have hdivZ_eq (Z : C) :
      divZ Z = ∑ E ∈ (divZ Z).support, divZ Z E • Finsupp.single E (1 : ℚ) := by
    calc
      divZ Z = ∑ E ∈ (divZ Z).support, Finsupp.single E (divZ Z E) :=
        (Finsupp.sum_single (divZ Z)).symm
      _ = _ := Finset.sum_congr rfl fun E _ => (Finsupp.smul_single_one E (divZ Z E)).symm
  have hExpandW : flatMap (pushW divW) =
      ∑ D ∈ divW.support, flatMap (pushW (divW D • Finsupp.single D 1)) :=
    (congrArg (fun c : IW →₀ ℚ => flatMap (pushW c)) hdivW_eq).trans
      (map_sum (flatMap.comp pushW) (fun D : IW => divW D • Finsupp.single D 1) divW.support)
  have hFiber' : ∀ D : IW,
      flatMap (pushW (divW D • Finsupp.single D 1)) =
        ∑ Z : C, divW D • (m Z •
          letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
            E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
            img Z E = some D} := hFin D Z
          letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
            E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
            img Z E = some D} := Fintype.ofFinite _
          ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
            E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
            img Z E = some D},
            (ram Z E.1 : ℚ) • pushZ Z (Finsupp.single E.1 1)) := by
    intro D
    refine ((flatMap.comp pushW).map_smul (divW D) (Finsupp.single D 1)).trans ?_
    refine (congrArg (fun c : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (k + (n : ℤ)) =>
      divW D • c) (hFiber D)).trans ?_
    exact Finset.smul_sum
  refine hExpandW.trans ((Finset.sum_congr rfl fun D _ => hFiber' D).trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp_rw [smul_comm (divW _) (m Z)]
  rw [← Finset.smul_sum]
  congr 1
  have hExpandZ : pushZ Z (divZ Z) =
      ∑ E ∈ (divZ Z).support, divZ Z E • pushZ Z (Finsupp.single E 1) := by
    refine (congrArg (pushZ Z) (hdivZ_eq Z)).trans ?_
    refine (map_sum (pushZ Z) (fun E => divZ Z E • Finsupp.single E 1) (divZ Z).support).trans ?_
    exact Finset.sum_congr rfl fun E _ => (pushZ Z).map_smul (divZ Z E) (Finsupp.single E 1)
  refine Eq.trans ?_ hExpandZ.symm
  -- Compare ∑ D ∈ divW.support, divW D • ∑ E : {E // img Z E = some D}, (ram Z E : ℚ) • pushZ Z (single E 1)
  -- with ∑ E ∈ (divZ Z).support, divZ Z E • pushZ Z (single E 1).
  have hFiber_eq : ∀ D ∈ divW.support,
      divW D •
        (letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D} := hFin D Z
        letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D} := Fintype.ofFinite _
        ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D},
          (ram Z E.1 : ℚ) • pushZ Z (Finsupp.single E.1 1)) =
      ∑ E ∈ (divZ Z).support with img Z E = some D,
        divZ Z E • pushZ Z (Finsupp.single E 1) := by
    intro D hD
    have _ : Finite {E : {E : IntegralClosedSubstack (N Z).source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
      img Z E = some D} := hFin D Z
    let _ : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
      img Z E = some D} := Fintype.ofFinite _
    rw [Finset.smul_sum]
    refine Finset.sum_nbij (fun E => E.1) ?_ ?_ ?_ ?_
    · intro E _
      rw [Finset.mem_filter, Finsupp.mem_support_iff]
      refine ⟨?_, E.2⟩
      have hDne : divW D ≠ 0 := Finsupp.mem_support_iff.mp hD
      rw [hdivW_apply D] at hDne
      have hDneZ : divisorialOrder K Y W k hW ν D.1
          (by simpa [D.2.2] using D.2.1) (Additive.ofMul r) ≠ 0 := by
        intro h0; exact hDne (by simp [h0])
      obtain ⟨hram, hord⟩ := (hOrd Z E.1).2 D E.2
      rw [hdivZ_apply Z E.1, hord]
      exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.mpr hram) hDneZ
    · intro E₁ _ E₂ _ hEq
      exact Subtype.ext hEq
    · intro E hE
      rw [Finset.mem_coe, Finset.mem_filter] at hE
      exact ⟨⟨E, hE.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro E _
      obtain ⟨_, hord⟩ := (hOrd Z E.1).2 D E.2
      rw [smul_smul, hdivW_apply D, hdivZ_apply Z E.1, hord]
      congr 1
      push_cast
      ring
  rw [Finset.sum_congr rfl hFiber_eq]
  -- Now ∑ D ∈ divW.support, ∑ E ∈ (divZ Z).support with img Z E = some D, ...
  -- equals ∑ E ∈ (divZ Z).support, ...
  have hMapsTo : ∀ E ∈ (divZ Z).support, ∃ D ∈ divW.support, img Z E = some D := by
    intro E hE
    have hEne : divZ Z E ≠ 0 := Finsupp.mem_support_iff.mp hE
    rw [hdivZ_apply Z E] at hEne
    cases hImg : img Z E with
    | none =>
      have h0 := (hOrd Z E).1 hImg
      exact (hEne (by simp [h0])).elim
    | some D =>
      refine ⟨D, ?_, rfl⟩
      rw [Finsupp.mem_support_iff, hdivW_apply D]
      obtain ⟨_, hord⟩ := (hOrd Z E).2 D hImg
      intro hD0
      have hD0Z : divisorialOrder K Y W k hW ν D.1
          (by simpa [D.2.2] using D.2.1) (Additive.ofMul r) = 0 := by
        exact_mod_cast hD0
      rw [hord, hD0Z, mul_zero] at hEne
      exact hEne (by simp)
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨D, _, hE, _⟩; exact hE
    · intro hE
      obtain ⟨D, hD, hImg⟩ := hMapsTo E hE
      exact ⟨D, hD, hE, hImg⟩
  · intro D₁ _ D₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro E hE₁ hE₂
    rw [Finset.mem_filter] at hE₁ hE₂
    exact hne (Option.some.inj (hE₁.2.symm.trans hE₂.2))

end HodgeAtoms.Stack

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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Ramification algebra for `flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal`:
the coefficient at `T` of the proper pushforward along `h_Z` of the principal divisor of
the pulled-back function `phi_Z(u)` on the normalization of `Z` is the order of `u` along
`D` times the `ram_Z(E)`-weighted sum of pushforward coefficients of the divisors `E`
over `D`, assuming pushforwards of divisors over other `D'` have coefficient `0` at `T`. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal_div_coeff"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal_div_coeff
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
        ∀ (u : (substackFunctionField Y W)ˣ)
          (T : {T : IntegralClosedSubstack
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f) //
              T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)})
          (hT : IsInverseImageComponent
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              f) D.1 T.1),
          ∀ Z : C,
            (∀ (E : {E : IntegralClosedSubstack (N Z).source //
                E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)})
              (D' : IW), img Z E = some D' → D' ≠ D →
              (cyclePushforward
                ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                  (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
                (k + (n : ℤ)) (Finsupp.single E 1)) T = 0) →
            (cyclePushforward
              ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
              (k + (n : ℤ))
              (principalDivisor K X (k + (n : ℤ)) Z.1 (hd Z) (N Z)
                (Units.map (φ Z).toMonoidHom u))) T =
            (divisorialOrder K Y W k hW ν D.1 (by simpa [D.2.2] using D.2.1)
                (Additive.ofMul u) : ℚ) *
              letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
                E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
                img Z E = some D} := hFin Z
              letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
                E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
                img Z E = some D} := Fintype.ofFinite _
              ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
                E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
                img Z E = some D},
                (ram Z E.1 : ℚ) *
                  (cyclePushforward
                    ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                      (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
                    (k + (n : ℤ)) (Finsupp.single E.1 1)) T := by
  classical
  intro C IW N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn' hZ hhZ hcompat
    u T hT Z hsupp
  letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
      img Z E = some D} := hFin Z
  letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
      img Z E = some D} := Fintype.ofFinite _
  set P := cyclePushforward
    ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
      (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z) (k + (n : ℤ)) with hP
  set divZ := principalDivisor K X (k + (n : ℤ)) Z.1 (hd Z) (N Z)
    (Units.map (φ Z).toMonoidHom u) with hdivZ
  set e : ℤ := divisorialOrder K Y W k hW ν D.1 (by simpa [D.2.2] using D.2.1)
    (Additive.ofMul u) with he
  have hdivE : ∀ E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)},
      divZ E = ((divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
        (by simpa [E.2.2] using E.2.1)
        (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) : ℤ) : ℚ) := by
    intro E
    rw [hdivZ]
    dsimp only [principalDivisor]
    rw [Finsupp.mapRange_apply]
    exact congrArg (fun z : ℤ => (z : ℚ))
      (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor _ _ E)
  have hterm : ∀ E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)},
      divZ E * (P (Finsupp.single E 1)) T =
        if img Z E = some D then
          (e : ℚ) * ((ram Z E : ℚ) * (P (Finsupp.single E 1)) T) else 0 := by
    intro E
    cases himg : img Z E with
    | none =>
      have h0 := (hVal Z E).1 himg u
      rw [hdivE E, h0]
      simp [himg]
    | some D' =>
      by_cases hD' : D' = D
      · have himgD : img Z E = some D := hD' ▸ himg
        obtain ⟨_, hord⟩ := (hVal Z E).2 D himgD
        have hord := hord u
        rw [← he] at hord
        rw [hdivE E, hord, if_pos (congrArg Option.some hD')]
        push_cast
        ring
      · have hc := hsupp E D' himg hD'
        rw [if_neg (fun h => hD' (Option.some.inj h)), hc]
        simp
  have hexpand : (P divZ) T =
      ∑ E ∈ divZ.support, divZ E * (P (Finsupp.single E 1)) T := by
    have h1 : divZ = ∑ E ∈ divZ.support, Finsupp.single E (divZ E) :=
      (Finsupp.sum_single divZ).symm
    conv_lhs => rw [h1]
    rw [map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro E _
    have hs : Finsupp.single E (divZ E) = divZ E • Finsupp.single E (1 : ℚ) := by simp
    rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hvan : ∀ E : {E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
        img Z E = some D}, E.1 ∉ divZ.support →
      (e : ℚ) * ((ram Z E.1 : ℚ) * (P (Finsupp.single E.1 1)) T) = 0 := by
    intro E hE
    have h0 : divZ E.1 = 0 := Finsupp.notMem_support_iff.mp hE
    rw [hdivE E.1] at h0
    obtain ⟨_, hord⟩ := (hVal Z E.1).2 D E.2
    have hord := hord u
    rw [← he] at hord
    have hzi : (ram Z E.1 : ℤ) * e = 0 := by
      have h0' : divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1.1
          (by simpa [E.1.2.2] using E.1.2.1)
          (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) = 0 := by
        exact_mod_cast h0
      exact hord.symm.trans h0'
    rcases mul_eq_zero.mp hzi with h | h
    · have hram0 : (ram Z E.1 : ℚ) = 0 := by
        have h' : ram Z E.1 = 0 := by exact_mod_cast h
        simp [h']
      simp [hram0]
    · have he0 : (e : ℚ) = 0 := by exact_mod_cast h
      simp [he0]
  calc (P divZ) T
      = ∑ E ∈ divZ.support, divZ E * (P (Finsupp.single E 1)) T := hexpand
    _ = ∑ E ∈ divZ.support,
          (if img Z E = some D then
            (e : ℚ) * ((ram Z E : ℚ) * (P (Finsupp.single E 1)) T) else 0) :=
        Finset.sum_congr rfl fun E _ => hterm E
    _ = ∑ E ∈ divZ.support.filter (fun E => img Z E = some D),
          (e : ℚ) * ((ram Z E : ℚ) * (P (Finsupp.single E 1)) T) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ E ∈ Finset.univ.filter
          (fun E : {E : {E : IntegralClosedSubstack (N Z).source //
            E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
            img Z E = some D} => E.1 ∈ divZ.support),
          (e : ℚ) * ((ram Z E.1 : ℚ) * (P (Finsupp.single E.1 1)) T) := by
        refine Finset.sum_bij (fun E hE => ⟨E, (Finset.mem_filter.mp hE).2⟩) ?_ ?_ ?_ ?_
        · intro E hE
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hE).1⟩
        · intro E₁ _ E₂ _ hEq
          exact congrArg Subtype.val hEq
        · intro E hE
          refine ⟨E.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE).2, E.2⟩, ?_⟩
          exact Subtype.ext rfl
        · intro E _
          rfl
    _ = ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D},
          (e : ℚ) * ((ram Z E.1 : ℚ) * (P (Finsupp.single E.1 1)) T) :=
        (Finset.sum_subset (Finset.filter_subset _ _)
          (fun E _ hE => hvan E (fun hmem =>
            hE (Finset.mem_filter.mpr ⟨Finset.mem_univ E, hmem⟩))))
    _ = (e : ℚ) * ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D},
          (ram Z E.1 : ℚ) * (P (Finsupp.single E.1 1)) T := by
        rw [Finset.mul_sum]

end HodgeAtoms.Stack

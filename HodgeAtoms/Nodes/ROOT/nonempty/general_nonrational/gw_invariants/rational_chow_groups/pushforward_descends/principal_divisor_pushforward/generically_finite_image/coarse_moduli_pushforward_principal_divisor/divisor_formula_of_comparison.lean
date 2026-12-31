module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_unique_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The divisor formula for a coarse moduli space `(M, π)` of the source `S = W~` of a
normalization datum, given a comparison isomorphism `e` (the factorization of `π`
through the whole substack of `M` with `ν* ∘ e⁻¹` the pullback along it): for every
unit `r` of the function field of `W`, `π` pushes the principal divisor of `r` on `S`
forward to `e(W)⁻¹` times the pushforward of the principal divisor of `e(r)` on the
normalization of the whole substack of `M`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison"]
theorem coarseModuli_divisorFormula_of_comparison {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole) :
    let comparison (e : substackFunctionField X W ≃+*
        substackFunctionField (StackOver.ofAlgSpace M) MWhole) : Prop :=
      ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
          π.left) ∧
        StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
          (ν.fieldIso.toRingHom.comp e.symm.toRingHom)
    ∀ e, comparison e → ∀ r : (substackFunctionField X W)ˣ,
      cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ hM π hπ k
          (principalDivisor K X k W hW ν r) =
        ((genericStabilizerOrder X W : ℚ)⁻¹) •
          cyclePushforward
            ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
              νM.sourceWhole.isFiniteType⟩
            hM
            (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
              νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W)
            (normalization_pushforward_proper (StackOver.ofAlgSpace M) MWhole νM) k
            (principalDivisor K (StackOver.ofAlgSpace M) k MWhole hMdim νM
              (Units.map e.toMonoidHom r)) := by
  classical
  intro _cmp e he f
  set hν := (⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
    ν.sourceWhole.isFiniteType⟩ : IsDeligneMumford ν.source.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source) with hhν
  set hνM := (⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
    νM.sourceWhole.isFiniteType⟩ : IsDeligneMumford νM.source.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack νM.source ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack νM.source) with hhνM
  set pM := (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
    νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W) with hpMd
  set hpM := normalization_pushforward_proper (StackOver.ofAlgSpace M) MWhole νM with hhpM
  set div1 := principalDivisor K X k W hW ν f with hdiv1d
  set div2 := principalDivisor K (StackOver.ofAlgSpace M) k MWhole hMdim νM
    (Units.map e.toMonoidHom f) with hdiv2d
  choose V1 r1 d1 hdata1 using fun i => cyclePushforward_single_spec hν hM π hπ k i
  choose V2 r2 d2 hdata2 using fun j => cyclePushforward_single_spec hνM hM pM hpM k j
  have hcoeff1 : ∀ i, div1 i =
      ((divisorialOrder K X W k hW ν i.1 (by simpa [i.2.2] using i.2.1)
        (Additive.ofMul f) : ℤ) : ℚ) := by
    intro i
    rw [hdiv1d]
    exact coeff_principalDivisor K X k W hW ν f i
  have hcoeff2 : ∀ j, div2 j =
      ((divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
          (by simpa [j.2.2] using j.2.1)
          (Additive.ofMul (Units.map e.toMonoidHom f)) : ℤ) : ℚ) := by
    intro j
    rw [hdiv2d]
    exact coeff_principalDivisor K (StackOver.ofAlgSpace M) k MWhole hMdim νM
      (Units.map e.toMonoidHom f) j
  have hterm1 : ∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (Z : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      V1 i ≠ Z.1 →
      (cyclePushforward hν hM π hπ k (Finsupp.single i 1)) Z = 0 := by
    intro i Z hne
    by_cases hcond : (V1 i).dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [(hdata1 i).2.2.2.2.1 hcond, Finsupp.single_apply,
        ite_eq_right (fun hEq => hne (congrArg Subtype.val hEq))]
    · rw [(hdata1 i).2.2.2.2.2 hcond]
      rfl
  have hterm1eq : ∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (Z : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      V1 i = Z.1 →
      (cyclePushforward hν hM π hπ k (Finsupp.single i 1)) Z =
        (d1 i : ℚ) * (genericStabilizerOrder (StackOver.ofAlgSpace M) (V1 i) : ℚ) /
          (genericStabilizerOrder ν.source i.1 : ℚ) := by
    intro i Z hV
    have hcond : (V1 i).dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
      rw [hV]; exact Z.2
    rw [(hdata1 i).2.2.2.2.1 hcond, Finsupp.single_apply, ite_eq_left (Subtype.ext hV)]
  have hterm2 : ∀ (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (Z : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      V2 j ≠ Z.1 →
      (cyclePushforward hνM hM pM hpM k (Finsupp.single j 1)) Z = 0 := by
    intro j Z hne
    by_cases hcond : (V2 j).dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [(hdata2 j).2.2.2.2.1 hcond, Finsupp.single_apply,
        ite_eq_right (fun hEq => hne (congrArg Subtype.val hEq))]
    · rw [(hdata2 j).2.2.2.2.2 hcond]
      rfl
  have hterm2eq : ∀ (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (Z : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      V2 j = Z.1 →
      (cyclePushforward hνM hM pM hpM k (Finsupp.single j 1)) Z =
        (d2 j : ℚ) * (genericStabilizerOrder (StackOver.ofAlgSpace M) (V2 j) : ℚ) /
          (genericStabilizerOrder νM.source j.1 : ℚ) := by
    intro j Z hV
    have hcond : (V2 j).dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
      rw [hV]; exact Z.2
    rw [(hdata2 j).2.2.2.2.1 hcond, Finsupp.single_apply, ite_eq_left (Subtype.ext hV)]
  have hsumZ : ∀ {ι β : Type (u + 1)} (s : Finset ι) (t : ι → β →₀ ℚ) (Z : β),
      (∑ i ∈ s, t i) Z = ∑ i ∈ s, (t i) Z := by
    intro ι β s t Z
    rw [← Finsupp.lapply_apply (R := ℚ) Z (∑ i ∈ s, t i), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.lapply_apply]
  have hexp1 : ∀ Z, (cyclePushforward hν hM π hπ k div1) Z =
      ∑ i ∈ div1.support, div1 i *
        (cyclePushforward hν hM π hπ k (Finsupp.single i 1)) Z := by
    intro Z
    have h1 : div1 = ∑ i ∈ div1.support, div1 i • Finsupp.single i (1 : ℚ) := by
      calc div1 = div1.sum Finsupp.single := (Finsupp.sum_single div1).symm
      _ = ∑ i ∈ div1.support, Finsupp.single i (div1 i) := rfl
      _ = ∑ i ∈ div1.support, div1 i • Finsupp.single i (1 : ℚ) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [h1, map_sum]
    rw [hsumZ]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hexp2 : ∀ Z, (cyclePushforward hνM hM pM hpM k div2) Z =
      ∑ j ∈ div2.support, div2 j *
        (cyclePushforward hνM hM pM hpM k (Finsupp.single j 1)) Z := by
    intro Z
    have h2 : div2 = ∑ j ∈ div2.support, div2 j • Finsupp.single j (1 : ℚ) := by
      calc div2 = div2.sum Finsupp.single := (Finsupp.sum_single div2).symm
      _ = ∑ j ∈ div2.support, Finsupp.single j (div2 j) := rfl
      _ = ∑ j ∈ div2.support, div2 j • Finsupp.single j (1 : ℚ) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [h2, map_sum]
    rw [hsumZ]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have collapse : ∀ {ι : Type (u + 1)} [DecidableEq ι] (s : Finset ι)
      (a : ι →₀ ℚ) (g : ι → ℚ) (i₀ : ι),
      (∀ i ∈ s, i ≠ i₀ → g i = 0) → (i₀ ∉ s → a i₀ = 0) →
      ∑ i ∈ s, a i * g i = a i₀ * g i₀ := by
    intro ι _ s a g i₀ hzero hnot
    by_cases hi₀ : i₀ ∈ s
    · exact Finset.sum_eq_single_of_mem i₀ hi₀
        (fun i hi hine => by rw [hzero i hi hine, mul_zero])
    · rw [hnot hi₀, zero_mul]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases h : i = i₀
      · subst h; exact absurd hi hi₀
      · rw [hzero i hi h, mul_zero]
  have hunique := coarseDivisor_unique_over k hk W hW ν M π hM hCoarse hπ MWhole hMtop
    hMdim νM hstab
  have hcorr := coarseDivisor_correspondence k hk W hW ν M π hM hCoarse hπ MWhole
    hMtop hMdim νM hstab
  have hlocal := coarseDivisor_local_identity k hk W hW ν M π hM hCoarse hπ MWhole
    hMtop hMdim νM hstab e he
  refine Finsupp.ext fun Z => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hex1 : ∃ i, V1 i = Z.1
  · obtain ⟨i₀, hi₀⟩ := hex1
    obtain ⟨j₀, V'₀, r'₀, d'₀, hP'₀, hV'₀⟩ := hcorr.1 i₀ (V1 i₀) (r1 i₀) (d1 i₀)
      ⟨(hdata1 i₀).1, (hdata1 i₀).2.1, (hdata1 i₀).2.2.1, (hdata1 i₀).2.2.2.1⟩
      (by rw [hi₀]; exact Z.2)
    have hV2j₀ : V2 j₀ = V'₀ := hunique.2.2.2 j₀ (V2 j₀) V'₀ (r2 j₀) (d2 j₀) r'₀ d'₀
      ⟨(hdata2 j₀).1, (hdata2 j₀).2.1, (hdata2 j₀).2.2.1, (hdata2 j₀).2.2.2.1⟩ hP'₀
    have hV2j₀Z : V2 j₀ = Z.1 := hV2j₀.trans (hV'₀.trans hi₀)
    have hL : (cyclePushforward hν hM π hπ k div1) Z =
        div1 i₀ * ((d1 i₀ : ℚ) *
          (genericStabilizerOrder (StackOver.ofAlgSpace M) (V1 i₀) : ℚ) /
          (genericStabilizerOrder ν.source i₀.1 : ℚ)) := by
      rw [hexp1 Z, collapse div1.support div1 _ i₀ ?_ ?_, hterm1eq i₀ Z hi₀]
      · intro i hi hine
        by_cases hVi : V1 i = Z.1
        · exact absurd (hunique.1 i i₀ (V1 i) (V1 i₀) (r1 i) (d1 i) (r1 i₀) (d1 i₀)
            ⟨(hdata1 i).1, (hdata1 i).2.1, (hdata1 i).2.2.1, (hdata1 i).2.2.2.1⟩
            ⟨(hdata1 i₀).1, (hdata1 i₀).2.1, (hdata1 i₀).2.2.1, (hdata1 i₀).2.2.2.1⟩
            (by rw [hVi, hi₀])) hine
        · exact hterm1 i Z hVi
      · intro hnot
        exact Finsupp.notMem_support_iff.mp hnot
    have hR : (cyclePushforward hνM hM pM hpM k div2) Z =
        div2 j₀ * ((d2 j₀ : ℚ) *
          (genericStabilizerOrder (StackOver.ofAlgSpace M) (V2 j₀) : ℚ) /
          (genericStabilizerOrder νM.source j₀.1 : ℚ)) := by
      rw [hexp2 Z, collapse div2.support div2 _ j₀ ?_ ?_, hterm2eq j₀ Z hV2j₀Z]
      · intro j hj hjne
        by_cases hVj : V2 j = Z.1
        · exact absurd (hunique.2.1 j j₀ (V2 j) (V2 j₀) (r2 j) (d2 j) (r2 j₀) (d2 j₀)
            ⟨(hdata2 j).1, (hdata2 j).2.1, (hdata2 j).2.2.1, (hdata2 j).2.2.2.1⟩
            ⟨(hdata2 j₀).1, (hdata2 j₀).2.1, (hdata2 j₀).2.2.1, (hdata2 j₀).2.2.2.1⟩
            (by rw [hVj, hV2j₀Z])) hjne
        · exact hterm2 j Z hVj
      · intro hnot
        exact Finsupp.notMem_support_iff.mp hnot
    have hA := hlocal f i₀ j₀ (V1 i₀) (V2 j₀) (r1 i₀) (d1 i₀) (r2 j₀) (d2 j₀)
      ⟨(hdata1 i₀).1, (hdata1 i₀).2.1, (hdata1 i₀).2.2.1, (hdata1 i₀).2.2.2.1⟩
      ⟨(hdata2 j₀).1, (hdata2 j₀).2.1, (hdata2 j₀).2.2.1, (hdata2 j₀).2.2.2.1⟩
      (hi₀.trans hV2j₀Z.symm)
    rw [hV2j₀, hV'₀] at hA
    have heW : (genericStabilizerOrder X W : ℚ) ≠ 0 := by
      exact_mod_cast (genericStabilizerOrder_pos X W).ne'
    have he1 : (genericStabilizerOrder ν.source i₀.1 : ℚ) ≠ 0 := by
      exact_mod_cast (genericStabilizerOrder_pos ν.source i₀.1).ne'
    have he2 : (genericStabilizerOrder νM.source j₀.1 : ℚ) ≠ 0 := by
      exact_mod_cast (genericStabilizerOrder_pos νM.source j₀.1).ne'
    rw [hL, hR, hcoeff1 i₀, hcoeff2 j₀, hV2j₀, hV'₀]
    field_simp
    linear_combination hA
  · have hnone2 : ∀ j, V2 j ≠ Z.1 := by
      intro j hj
      obtain ⟨i, V', r', d', hP', hV'⟩ := hcorr.2 j (V2 j) (r2 j) (d2 j)
        ⟨(hdata2 j).1, (hdata2 j).2.1, (hdata2 j).2.2.1, (hdata2 j).2.2.2.1⟩
        (by rw [hj]; exact Z.2)
      have hV1i : V1 i = V' := hunique.2.2.1 i (V1 i) V' (r1 i) (d1 i) r' d'
        ⟨(hdata1 i).1, (hdata1 i).2.1, (hdata1 i).2.2.1, (hdata1 i).2.2.2.1⟩ hP'
      exact hex1 ⟨i, hV1i.trans (hV'.trans hj)⟩
    have hL0 : (cyclePushforward hν hM π hπ k div1) Z = 0 := by
      rw [hexp1 Z]
      apply Finset.sum_eq_zero
      intro i _
      rw [hterm1 i Z (fun hVi => hex1 ⟨i, hVi⟩), mul_zero]
    have hR0 : (cyclePushforward hνM hM pM hpM k div2) Z = 0 := by
      rw [hexp2 Z]
      apply Finset.sum_eq_zero
      intro j _
      rw [hterm2 j Z (hnone2 j), mul_zero]
    rw [hL0, hR0, mul_zero]

end HodgeAtoms.Stack

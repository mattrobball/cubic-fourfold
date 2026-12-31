module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.inverse_image_component_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_pullback_length_mul
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Composition of flat pullbacks on rational Chow groups, including the grading shift. -/
@[blueprint "stack_rational_flat_pullback_comp"]
theorem rationalChowFlatPullback_comp
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r s : ℕ)
    (hfd : IsPureRelativeDimensionDMStacks f.left r)
    (hgd : IsPureRelativeDimensionDMStacks g.left s) (k : ℤ) :
    let fg : StackOver.Hom X Z :=
      Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f])
    ∃ (hfg : IsFlatMorphismDMStacks fg.left)
      (hfgd : IsPureRelativeDimensionDMStacks fg.left (s + r)),
      ∀ z : rationalChowGroup Z.X k,
        rationalChowReindex (X := X.X)
          (show k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) by omega)
          (rationalChowFlatPullback hX hZ fg hfg (s + r) hfgd k z) =
        rationalChowFlatPullback hX hY f hf r hfd (k + (s : ℤ))
          (rationalChowFlatPullback hY hZ g hg s hgd k z) := by
  intro fg
  obtain ⟨hfg, hfgd⟩ := flat_and_pure_rel_dim_comp hX hY hZ f g hf hg r s hfd hgd
  refine ⟨hfg, hfgd, fun z => ?_⟩
  have hdeg : k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) := by omega
  have hcast_single : ∀ {m₁ m₂ : ℤ} (hm : m₁ = m₂)
      (W : IntegralSubstack.IntegralClosedSubstack X)
      (hW₁ : W.dimension = WithBot.some (Int.toNat m₁ : ℕ∞)) (hm₁ : 0 ≤ m₁) (q : ℚ),
      LinearEquiv.cast (R := ℚ)
        (M := rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hm
        (Finsupp.single ⟨W, hW₁, hm₁⟩ q) =
      Finsupp.single ⟨W, hm ▸ hW₁, hm ▸ hm₁⟩ q := by
    intro m₁ m₂ hm W hW₁ hm₁ q
    subst hm
    rfl
  have hBasis : ∀ (V : {V : IntegralSubstack.IntegralClosedSubstack Z //
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      LinearEquiv.cast (R := ℚ)
        (M := rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hdeg
        (flatPullbackBasisCycle hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2
          (flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2)) =
      flatPullbackCycleMap hX hY f hf r hfd
        (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ))
        (flatPullbackBasisCycle hY hZ g hg s hgd k V.1 V.2.1 V.2.2
          (flat_pullback_dimension_over_field K hY hZ g hg s hgd k V.1 V.2.1 V.2.2)) := by
    intro V
    classical
    let hDim_fg := flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2
    let hDim_g := flat_pullback_dimension_over_field K hY hZ g hg s hgd k V.1 V.2.1 V.2.2
    let hDim_f := flat_pullback_dimension_over_field K hX hY f hf r hfd
    let := inverse_image_components_finite hX hZ fg hfg V.1
    let := Fintype.ofFinite {W : IntegralSubstack.IntegralClosedSubstack X //
      IsInverseImageComponent fg V.1 W}
    let := inverse_image_components_finite hY hZ g hg V.1
    let := Fintype.ofFinite {U : IntegralSubstack.IntegralClosedSubstack Y //
      IsInverseImageComponent g V.1 U}
    have hL :
        LinearEquiv.cast (R := ℚ)
          (M := rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hdeg
          (flatPullbackBasisCycle hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2 hDim_fg) =
        ∑ W : {W : IntegralSubstack.IntegralClosedSubstack X // IsInverseImageComponent fg V.1 W},
          Finsupp.single
            ⟨W.1, hdeg ▸ hDim_fg W.1 W.2, hdeg ▸ add_nonneg V.2.2 (Int.natCast_nonneg (s + r))⟩
            (Classical.choose (inverse_image_length_exists hX hZ fg V.1 W.1 W.2)) := by
      simp only [flatPullbackBasisCycle, map_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      exact hcast_single hdeg W.1 (hDim_fg W.1 W.2)
        (add_nonneg V.2.2 (Int.natCast_nonneg (s + r))) _
    have hR :
        flatPullbackCycleMap hX hY f hf r hfd hDim_f (k + (s : ℤ))
          (flatPullbackBasisCycle hY hZ g hg s hgd k V.1 V.2.1 V.2.2 hDim_g) =
        ∑ U : {U : IntegralSubstack.IntegralClosedSubstack Y // IsInverseImageComponent g V.1 U},
          (Classical.choose (inverse_image_length_exists hY hZ g V.1 U.1 U.2)) •
            flatPullbackBasisCycle hX hY f hf r hfd (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
              (add_nonneg V.2.2 (Int.natCast_nonneg s))
              (hDim_f (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                (add_nonneg V.2.2 (Int.natCast_nonneg s))) := by
      simp only [flatPullbackBasisCycle, map_sum, flatPullbackCycleMap,
        Finsupp.linearCombination_single]
    have hsum_apply : ∀ {α ι : Type (u + 1)} (t : Finset ι) (g : ι → α →₀ ℚ) (x : α),
        (∑ i ∈ t, g i) x = ∑ i ∈ t, g i x := fun _ _ _ => by simp
    rw [hL, hR]
    ext W₀
    rw [hsum_apply, hsum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hW₀ : IsInverseImageComponent fg V.1 W₀.1
    · have hLHS_val :
          (∑ W : {W : IntegralSubstack.IntegralClosedSubstack X // IsInverseImageComponent fg V.1 W},
            (Finsupp.single
              ⟨W.1, hdeg ▸ hDim_fg W.1 W.2, hdeg ▸ add_nonneg V.2.2 (Int.natCast_nonneg (s + r))⟩
              (Classical.choose (inverse_image_length_exists hX hZ fg V.1 W.1 W.2))) W₀) =
          Classical.choose (inverse_image_length_exists hX hZ fg V.1 W₀.1 hW₀) := by
        rw [Finset.sum_eq_single ⟨W₀.1, hW₀⟩]
        · simp
        · intro W _ hne
          refine Finsupp.single_eq_of_ne ?_
          intro heq
          apply hne
          exact Subtype.ext (congrArg Subtype.val heq).symm
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      obtain ⟨U₀, ⟨hU₀, hW₀U₀⟩, hU₀_uniq⟩ :=
        (inverse_image_component_comp hX hY hZ f g hf V.1).1 W₀.1 hW₀
      have hRHS_val :
          (∑ U : {U : IntegralSubstack.IntegralClosedSubstack Y // IsInverseImageComponent g V.1 U},
            Classical.choose (inverse_image_length_exists hY hZ g V.1 U.1 U.2) *
              (flatPullbackBasisCycle hX hY f hf r hfd (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                (add_nonneg V.2.2 (Int.natCast_nonneg s))
                (hDim_f (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                  (add_nonneg V.2.2 (Int.natCast_nonneg s)))) W₀) =
          Classical.choose (inverse_image_length_exists hY hZ g V.1 U₀ hU₀) *
            Classical.choose (inverse_image_length_exists hX hY f U₀ W₀.1 hW₀U₀) := by
        rw [Finset.sum_eq_single ⟨U₀, hU₀⟩]
        · congr 1
          let := inverse_image_components_finite hX hY f hf U₀
          let := Fintype.ofFinite {W : IntegralSubstack.IntegralClosedSubstack X //
            IsInverseImageComponent f U₀ W}
          simp only [flatPullbackBasisCycle]
          rw [hsum_apply]
          rw [Finset.sum_eq_single ⟨W₀.1, hW₀U₀⟩]
          · simp
          · intro W _ hne
            refine Finsupp.single_eq_of_ne ?_
            intro heq
            apply hne
            exact Subtype.ext (congrArg Subtype.val heq).symm
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro U _ hUne
          have hinner :
              (flatPullbackBasisCycle hX hY f hf r hfd (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                (add_nonneg V.2.2 (Int.natCast_nonneg s))
                (hDim_f (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                  (add_nonneg V.2.2 (Int.natCast_nonneg s)))) W₀ = 0 := by
            let := inverse_image_components_finite hX hY f hf U.1
            let := Fintype.ofFinite {W : IntegralSubstack.IntegralClosedSubstack X //
              IsInverseImageComponent f U.1 W}
            simp only [flatPullbackBasisCycle]
            rw [hsum_apply]
            refine Finset.sum_eq_zero fun W _ => Finsupp.single_eq_of_ne ?_
            intro heq
            have hWeq : W.1 = W₀.1 := (congrArg Subtype.val heq).symm
            have hW₀U : IsInverseImageComponent f U.1 W₀.1 := hWeq ▸ W.2
            have hUeq : U.1 = U₀ := hU₀_uniq U.1 ⟨U.2, hW₀U⟩
            exact hUne (Subtype.ext hUeq)
          rw [hinner, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hLHS_val, hRHS_val]
      exact flat_pullback_length_mul hX hY hZ f g hf r hfd V.1 U₀ W₀.1 hU₀ hW₀U₀ hW₀
        _ _ _
        (Classical.choose_spec (inverse_image_length_exists hY hZ g V.1 U₀ hU₀))
        (Classical.choose_spec (inverse_image_length_exists hX hY f U₀ W₀.1 hW₀U₀))
        (Classical.choose_spec (inverse_image_length_exists hX hZ fg V.1 W₀.1 hW₀))
    · have hLHS_val :
          (∑ W : {W : IntegralSubstack.IntegralClosedSubstack X // IsInverseImageComponent fg V.1 W},
            (Finsupp.single
              ⟨W.1, hdeg ▸ hDim_fg W.1 W.2, hdeg ▸ add_nonneg V.2.2 (Int.natCast_nonneg (s + r))⟩
              (Classical.choose (inverse_image_length_exists hX hZ fg V.1 W.1 W.2))) W₀) = 0 := by
        refine Finset.sum_eq_zero fun W _ => Finsupp.single_eq_of_ne ?_
        intro heq
        exact hW₀ ((congrArg Subtype.val heq).symm ▸ W.2)
      have hRHS_val :
          (∑ U : {U : IntegralSubstack.IntegralClosedSubstack Y // IsInverseImageComponent g V.1 U},
            Classical.choose (inverse_image_length_exists hY hZ g V.1 U.1 U.2) *
              (flatPullbackBasisCycle hX hY f hf r hfd (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                (add_nonneg V.2.2 (Int.natCast_nonneg s))
                (hDim_f (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                  (add_nonneg V.2.2 (Int.natCast_nonneg s)))) W₀) = 0 := by
        refine Finset.sum_eq_zero fun U _ => ?_
        have hinner :
            (flatPullbackBasisCycle hX hY f hf r hfd (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
              (add_nonneg V.2.2 (Int.natCast_nonneg s))
              (hDim_f (k + (s : ℤ)) U.1 (hDim_g U.1 U.2)
                (add_nonneg V.2.2 (Int.natCast_nonneg s)))) W₀ = 0 := by
          let := inverse_image_components_finite hX hY f hf U.1
          let := Fintype.ofFinite {W : IntegralSubstack.IntegralClosedSubstack X //
            IsInverseImageComponent f U.1 W}
          simp only [flatPullbackBasisCycle]
          rw [hsum_apply]
          refine Finset.sum_eq_zero fun W _ => Finsupp.single_eq_of_ne ?_
          intro heq
          have hW₀U : IsInverseImageComponent f U.1 W₀.1 := (congrArg Subtype.val heq).symm ▸ W.2
          exact hW₀ ((inverse_image_component_comp hX hY hZ f g hf V.1).2 U.1 W₀.1 U.2 hW₀U)
        rw [hinner, mul_zero]
      rw [hLHS_val, hRHS_val]
  have hCycle : ∀ c : rationalCycleGroupDMStack Z hZ.1 hZ.2.1 hZ.2.2 k,
      LinearEquiv.cast (R := ℚ)
        (M := rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hdeg
        (flatPullbackCycleMap hX hZ fg hfg (s + r) hfgd
          (flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k c) =
      flatPullbackCycleMap hX hY f hf r hfd
        (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ))
        (flatPullbackCycleMap hY hZ g hg s hgd
          (flat_pullback_dimension_over_field K hY hZ g hg s hgd) k c) := by
    have hmap :
        (LinearEquiv.cast (R := ℚ)
          (M := rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hdeg).toLinearMap.comp
          (flatPullbackCycleMap hX hZ fg hfg (s + r) hfgd
            (flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k) =
        (flatPullbackCycleMap hX hY f hf r hfd
          (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ))).comp
          (flatPullbackCycleMap hY hZ g hg s hgd
            (flat_pullback_dimension_over_field K hY hZ g hg s hgd) k) := by
      apply Finsupp.lhom_ext'
      intro V
      apply LinearMap.ext_ring
      simpa [flatPullbackCycleMap, Finsupp.linearCombination_single] using hBasis V
    intro c
    exact LinearMap.congr_fun hmap c
  have hReindex_eX : ∀ {m n : ℤ} (h : m = n)
      (c₁ : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 m)
      (c₂ : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 n),
      LinearEquiv.cast (R := ℚ)
        (M := rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h c₁ = c₂ →
      rationalChowReindex (X := X.X) h
        ((rationalChowQuotientComparison X hX m).exists.choose (Submodule.Quotient.mk c₁)) =
      (rationalChowQuotientComparison X hX n).exists.choose (Submodule.Quotient.mk c₂) := by
    intro m n h c₁ c₂ hc
    subst h
    change c₁ = c₂ at hc
    subst hc
    rfl
  let eZ := (rationalChowQuotientComparison Z hZ k).exists.choose
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (rationalEquivalenceSubspace K Z hZ k)
    (eZ.symm z)
  have hLHS :
      rationalChowFlatPullback hX hZ fg hfg (s + r) hfgd k z =
      (rationalChowQuotientComparison X hX (k + ((s + r : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk
          (flatPullbackCycleMap hX hZ fg hfg (s + r) hfgd
            (flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k c)) := by
    simp only [rationalChowFlatPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
      show (rationalChowQuotientComparison Z hZ k).exists.choose.symm z =
        Submodule.Quotient.mk c from hc.symm]
    erw [FlatPullback_mkQ, Submodule.mapQ_apply]
  have hRHS :
      rationalChowFlatPullback hX hY f hf r hfd (k + (s : ℤ))
        (rationalChowFlatPullback hY hZ g hg s hgd k z) =
      (rationalChowQuotientComparison X hX ((k + (s : ℤ)) + (r : ℤ))).exists.choose
        (Submodule.Quotient.mk
          (flatPullbackCycleMap hX hY f hf r hfd
            (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ))
            (flatPullbackCycleMap hY hZ g hg s hgd
              (flat_pullback_dimension_over_field K hY hZ g hg s hgd) k c))) := by
    simp only [rationalChowFlatPullback, FlatPullback_mkQ, Submodule.mapQ_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,
      show (rationalChowQuotientComparison Z hZ k).exists.choose.symm z =
        Submodule.Quotient.mk c from hc.symm]
  rw [hLHS, hRHS]
  exact hReindex_eX hdeg _ _ (hCycle c)

end HodgeAtoms.Stack

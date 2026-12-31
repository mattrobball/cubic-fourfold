module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_scheme.components
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_scheme.lengths
import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_unique_substack
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import Mathlib.CategoryTheory.Limits.Shapes.Connected

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- On the stack `h_U` of a scheme `U` (with any structure map), the rational Chow comparison of
`rational_chow_quotient_comparison` followed by the scheme comparison of `def.chow.stack_chow_scheme`
sends the class of an integral closed substack `Z` of dimension `d` to the class of the point
`x : U` whose point of `h_U` is the generic point of `Z`. -/
private theorem quotientComparison_single_scheme (K : Type u) [Field K] (U : Scheme.{u})
    [U.Over (Spec (.of K))] [LocallyOfFiniteType (U ↘ Spec (.of K))] [IsLocallyNoetherian U]
    (s : StackInGroupoids.Hom (schemeStack U) (schemeStack (Spec (.of K))))
    (hX : IsDeligneMumford (⟨schemeStack U, s⟩ : StackOver (Spec (.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (⟨schemeStack U, s⟩ : StackOver (Spec (.of K))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (⟨schemeStack U, s⟩ : StackOver (Spec (.of K))))
    (d : ℤ) (Z : {Z : IntegralClosedSubstack (⟨schemeStack U, s⟩ : StackOver (Spec (.of K))) //
        Z.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) :
    ∃ x : U, (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        closure {(StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)} =
          Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ Z.1.W).left))) ∧
      ∃ β : Chow.cyclesOfDimension U d,
        (β : AlgebraicCycle U ℤ) = Function.locallyFinsuppWithin.single x 1 ∧
        ((exists_addEquiv_chowGroup_schemeStack K U d).choose.toIntLinearEquiv.toLinearMap.baseChange
            ℚ) ((rationalChowQuotientComparison _ hX d).exists.choose
              (Submodule.Quotient.mk (Finsupp.single Z 1))) =
          (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass β := by
  obtain ⟨T, t, ht, hts⟩ := Z.1.etaleAtlas_exists
  obtain ⟨ξ, α, hξ, hα, hgen⟩ :=
    (rationalChowQuotientComparison _ hX d).exists.choose_spec.2 Z T t ht hts
  obtain ⟨ξ', hξ'⟩ := rationalCycleBasisGenericPoint _ hX Z.1
  have hφ := isHomeomorph_stackPointsOfScheme_id U
  obtain ⟨x, rfl⟩ := hφ.surjective ξ
  have hξξ' : ξ' = StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x := by
    have hT0 : T0Space (StackPoints (schemeStack U)) :=
      hφ.homeomorph.symm.isEmbedding.t0Space
    exact (inseparable_iff_closure_eq.mpr ((hξ' T t ht hts).trans hξ.symm)).eq
  obtain ⟨e₀, he₀⟩ := exists_addEquiv_cyclesOfDimension_schemeStack U d
  refine ⟨x, fun T' t' ht' hts' => ?_, e₀ α, ?_, ?_⟩
  · rw [← hξξ']
    exact hξ' T' t' ht' hts'
  · ext y
    rw [he₀, hα]
    simp [Function.locallyFinsuppWithin.single_apply, hφ.injective.eq_iff]
  · rw [hgen, LinearMap.baseChange_tmul]
    congr 1
    exact (exists_addEquiv_chowGroup_schemeStack K U d).choose_spec α (e₀ α) (fun y => he₀ α y)

/-- For a morphism of schemes, scheme flat pullback and stack flat pullback
agree under the comparisons of the Chow groups. -/
@[blueprint "stack_rational_flat_pullback_scheme"]
theorem rationalChowFlatPullback_scheme (K : Type u) [Field K] {U V : Scheme.{u}}
    [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (f : U ⟶ V) [f.IsOver (Spec (.of K))] [Flat f] (r : ℕ) [PureRelativeDimension r f]
    (k : ℤ) :
    let B := Spec (.of K)
    let X : StackOver B := ⟨schemeStack U,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (U ↘ B))⟩
    let Y : StackOver B := ⟨schemeStack V,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (V ↘ B))⟩
    ∀ (hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (g : StackOver.Hom X Y),
      g.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map f) →
      ∀ (hg : IsFlatMorphismDMStacks g.left) (hr : IsPureRelativeDimensionDMStacks g.left r),
        let eX := (exists_addEquiv_chowGroup_schemeStack K U (k + (r : ℤ))).choose
        let eY := (exists_addEquiv_chowGroup_schemeStack K V k).choose
        let schemePull :=
          (HodgeAtoms.Chow.ChowGroup.flatPullback K f r (n := k)).toIntLinearMap.baseChange ℚ
        (eX.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
            (rationalChowFlatPullback hX hY g hg r hr k) =
          schemePull.comp (eY.toIntLinearEquiv.toLinearMap.baseChange ℚ) := by
  intro B X Y hX hY g hgl hg hr eX eY schemePull
  classical
  set eY' := (rationalChowQuotientComparison Y hY k).exists.choose with heY'
  have key : ∀ W : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      (eX.toIntLinearEquiv.toLinearMap.baseChange ℚ) (rationalChowFlatPullback hX hY g hg r hr k
        (eY' (Submodule.Quotient.mk (Finsupp.single W 1)))) =
      schemePull ((eY.toIntLinearEquiv.toLinearMap.baseChange ℚ)
        (eY' (Submodule.Quotient.mk (Finsupp.single W 1)))) := by
    intro W
    obtain ⟨y, hyGen, βW, hβW, hW⟩ := quotientComparison_single_scheme K V _ hY k W
    have hpull : Chow.ChowGroup.flatPullback K f r (Chow.cycleClass βW) =
        Chow.cycleClass (Chow.closedSubschemeCycle
          (pullback.fst f (AlgebraicGeometry.cycleComponentι V y)) (k + r)) := by
      rw [Chow.ChowGroup.flatPullback_cycleClass]
      congr 1
      apply Subtype.ext
      ext x
      rw [Chow.cyclesFlatPullback_apply, finsum_eq_single _ y (fun y' hy' => by
        simp [hβW, Function.locallyFinsuppWithin.single_apply, hy'])]
      simp [hβW, Function.locallyFinsuppWithin.single_apply]
    have hR : schemePull ((eY.toIntLinearEquiv.toLinearMap.baseChange ℚ)
        (eY' (Submodule.Quotient.mk (Finsupp.single W 1)))) = (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass
          (Chow.closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι V y))
            (k + r)) := by
      rw [hW]
      simp only [schemePull, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
        hpull]
    rw [hR]
    simp only [rationalChowFlatPullback, LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [LinearEquiv.symm_apply_apply]
    simp only [FlatPullback_mkQ, Submodule.mapQ_apply, flatPullbackCycleMap,
      Finsupp.linearCombination_single, one_smul, flatPullbackBasisCycle]
    have hkn : 0 ≤ k + (r : ℤ) := add_nonneg W.2.2 (Int.natCast_nonneg r)
    have hterm : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W.1 Z},
        ∃ x : U, (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t →
          IsRepresentableWith (HoldsViaSome @Surjective) t →
          closure {(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)} =
            Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver X Z.1.W).left))) ∧
        ∃ β : Chow.cyclesOfDimension U (k + r),
          (β : AlgebraicCycle U ℤ) = Function.locallyFinsuppWithin.single x 1 ∧
          ∀ (Z' : {Z' : IntegralClosedSubstack X //
              Z'.dimension = WithBot.some (Int.toNat (k + (r : ℤ)) : ℕ∞) ∧ 0 ≤ k + (r : ℤ)}),
            Z'.1 = Z.1 → ∀ m : ℚ,
              (eX.toIntLinearEquiv.toLinearMap.baseChange ℚ)
                ((rationalChowQuotientComparison X hX (k + (r : ℤ))).exists.choose
                  (Submodule.Quotient.mk (Finsupp.single Z' m))) =
                m • ((1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass β) := by
      intro Z
      obtain ⟨x, hgen, β, hβ, hv⟩ := quotientComparison_single_scheme K U _ hX (k + (r : ℤ))
        ⟨Z.1, flat_pullback_dimension_over_field K hX hY g hg r hr k W.1 W.2.1 W.2.2 Z.1 Z.2, hkn⟩
      refine ⟨x, hgen, β, hβ, fun Z' hZ' m => ?_⟩
      obtain rfl : Z' = ⟨Z.1, flat_pullback_dimension_over_field K hX hY g hg r hr k W.1 W.2.1
          W.2.2 Z.1 Z.2, hkn⟩ := Subtype.ext hZ'
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul, hv]
    choose xf hxf βf hβf hval using hterm
    rw [← Submodule.mkQ_apply, map_sum, map_sum, map_sum]
    simp only [Submodule.mkQ_apply]
    rw [Finset.sum_congr rfl fun Z _ => hval Z ⟨Z.1, flat_pullback_dimension_over_field K hX hY g
      hg r hr k W.1 W.2.1 W.2.2 Z.1 Z.2, hkn⟩ rfl
      (Classical.choose (inverse_image_length_exists hX hY g W.1 Z.1 Z.2))]
    have hlen : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W.1 Z},
        Classical.choose (inverse_image_length_exists hX hY g W.1 Z.1 Z.2) =
          ((Chow.closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι V y))
            (k + r) : AlgebraicCycle U ℤ) (xf Z) : ℚ) := fun Z =>
      rationalChowFlatPullback_scheme_lengths K f r k hX hY g hgl hg hr W.1 W.2.1 W.2.2
        y hyGen Z.1 (xf Z) (hxf Z) _ (Classical.choose_spec
          (inverse_image_length_exists hX hY g W.1 Z.1 Z.2))
    simp only [hlen]
    have hsm : ∀ (n : ℤ) (v : Chow.ChowGroup U (k + r)),
        (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] v) = (1 : ℚ) ⊗ₜ[ℤ] (n • v) := by
      intro n v
      rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
    simp only [hsm, ← map_zsmul, ← TensorProduct.tmul_sum, ← map_sum]
    congr 2
    have hφ := isHomeomorph_stackPointsOfScheme_id U
    have hgenEq : ∀ (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W.1 Z}) (x' : U),
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t →
          IsRepresentableWith (HoldsViaSome @Surjective) t →
          closure {(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x')} =
            Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver X Z.1.W).left))) → xf Z = x' := by
      intro Z x' hx'
      obtain ⟨T, t, ht, hts⟩ := Z.1.etaleAtlas_exists
      have h2 := inseparable_iff_closure_eq.mpr ((hxf Z T t ht hts).trans (hx' T t ht hts).symm)
      exact (hφ.isInducing.inseparable_iff.mp h2).eq
    have hinj : ∀ Z₁ Z₂ : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W.1 Z},
        xf Z₁ = xf Z₂ → Z₁ = Z₂ := by
      intro Z₁ Z₂ h
      apply Subtype.ext
      refine rationalCycleBasisUniqueSubstack X hX Z₁.1 Z₂.1 _ (hxf Z₁) ?_
      rw [h]
      exact hxf Z₂
    apply Subtype.ext
    ext x
    push_cast
    simp only [ Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, hβf,
      smul_eq_mul, Function.locallyFinsuppWithin.single_apply]
    by_cases hx : ∃ Z, xf Z = x
    · obtain ⟨Z, rfl⟩ := hx
      rw [Finset.sum_eq_single Z]
      · simp
      · intro Z' _ hZ'
        simp [show ¬ xf Z = xf Z' from fun h => hZ' (hinj Z' Z h.symm)]
      · intro h
        simp at h
    · rw [Finset.sum_eq_zero]
      · by_contra hC
        obtain ⟨Z, hZ, hgen⟩ := rationalChowFlatPullback_scheme_components K f r k hX hY g hgl hg
          hr W.1 W.2.1 W.2.2 y hyGen x (fun h => hC h.symm)
        exact hx ⟨⟨Z, hZ⟩, hgenEq ⟨Z, hZ⟩ x hgen⟩
      · intro Z _
        simp [show ¬ x = xf Z from fun h => hx ⟨Z, h.symm⟩]
  apply LinearMap.ext
  intro w
  obtain ⟨q, rfl⟩ := eY'.surjective w
  induction q using Submodule.Quotient.induction_on with
  | H p =>
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [Submodule.Quotient.mk_add, map_add, LinearMap.map_add, LinearMap.map_add, hp, hq]
    | single W c =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, LinearMap.map_smul,
        LinearMap.map_smul, LinearMap.comp_apply, LinearMap.comp_apply, key W]

end HodgeAtoms.Stack

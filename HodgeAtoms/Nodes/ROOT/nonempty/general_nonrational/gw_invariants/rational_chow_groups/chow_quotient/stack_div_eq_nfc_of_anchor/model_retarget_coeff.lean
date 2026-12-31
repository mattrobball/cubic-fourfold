module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_nfc_eq_weighted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_negative_coeff_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_source_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_divisor_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_toStack_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- If both integral closed substacks have dimension `k + 1` in the printed
dimension convention of `normalizationFiberCoefficient`, for arbitrary integer `k`,
normalization data on the first can be retargeted so that its fibre coefficient is
preserved under the induced identifications of the points, function fields, and representatives. -/
@[blueprint "stack_div_anchor_model_retarget_coeff"]
theorem stackDivAnchorModelRetargetCoeff {K K' F : Type u}
    [Field K] [Field K'] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (k : ℤ)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (W' : IntegralClosedSubstack Y)
    (hW' : W'.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)
    (ht' : IsRepresentableWith (HoldsViaSome @Etale) t')
    (hts' : IsRepresentableWith (HoldsViaSome @Surjective) t')
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t'.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)))
    (hToStack : W'.W.toStack = W.W.toStack)
    (ν : normalizationDatum X W)
    (f : (substackFunctionField X W)ˣ)
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
    ∃ νY : normalizationDatum Y W',
      normalizationFiberCoefficient Y k W' hW' νY
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))) (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm) =
      normalizationFiberCoefficient X k W hW ν f r₀ := by
  obtain ⟨νY⟩ := IntegralSubstack.dmStackNormalization_exists K' Y W'
  refine ⟨νY, ?_⟩
  by_cases hk : 0 ≤ k
  · obtain ⟨Φ, Ψ, hΦΨ, hΨΦ, hΦν, hΨν⟩ :=
      stackDivAnchorModelRetargetSourceEquiv X Y W W' hToStack ν νY
    have hEmbedded : Eq.ndrec
        (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          ClosedSubstack w.1) W'.W hY = W.W :=
      (stackDivAnchorModelToStackEq X Y ξ ζ hY W U₀ t₀ ht₀ hts₀ hξ
        W' U' t' ht' hts' hζ).2
    obtain ⟨e, hcorr, hdeg⟩ :=
      stackDivAnchorModelRetargetDivisorEquiv X Y ξ ζ hY k hk W W' hToStack hEmbedded ν νY
        Φ Ψ hΦΨ hΨΦ hΦν hΨν r₀
    have hcoeff := fun D =>
      stackDivAnchorModelRetargetPrincipalDivisor X Y ξ ζ hY k hk W hW
        U₀ t₀ ht₀ hts₀ hξ W' hW' U' t' ht' hts' hζ hToStack ν νY Φ Ψ
        hΦΨ hΨΦ hΦν hΨν f D (e D) (hcorr D)
    apply Int.cast_injective (α := ℚ)
    rw [stack_div_nfc_eq_weighted Y k hk W' hW' νY _ _,
      stack_div_nfc_eq_weighted X k hk W hW ν f r₀]
    dsimp only
    refine Finset.sum_equiv e.symm (fun D₂ => ?_) (fun D₂ _ => ?_)
    · simp only [Finsupp.mem_support_iff, ne_eq]
      have h := hcoeff (e.symm D₂)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
    · have h1 := hcoeff (e.symm D₂)
      rw [Equiv.apply_symm_apply] at h1
      have h2 := hdeg (e.symm D₂)
      rw [Equiv.apply_symm_apply] at h2
      rw [← h2, ← h1]
  · have hk' : k < 0 := by omega
    rw [stackDivAnchorNegativeCoeffZero Y k hk' W' hW' νY _ _,
      stackDivAnchorNegativeCoeffZero X k hk' W hW ν f r₀]

end HodgeAtoms.Stack

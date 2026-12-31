module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_principal_divisor_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_principal_divisor_generic_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Under an equivalence between the sources of two normalization data of integral
closed substacks with the same underlying stack, compatible with the normalization
morphisms, corresponding `k`-dimensional integral closed substacks of the sources
have the same coefficient in the principal divisor of a unit of the first function
field and of its transport to the second function field along the canonical
generic-point identifications. -/
@[blueprint "stack_div_anchor_model_retarget_principal_divisor"]
theorem stackDivAnchorModelRetargetPrincipalDivisor {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (k : ℤ) (hk : 0 ≤ k)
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
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (Ψ : StackInGroupoids.Hom νY.source.X ν.source.X)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _)))
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
      ν.nu.left))
    (hΨν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp ν.nu.left)
      (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack)))
    (f : (substackFunctionField X W)ˣ)
    (D₁ : {D : IntegralClosedSubstack ν.source //
      D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k})
    (D₂ : {D : IntegralClosedSubstack νY.source //
      D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k})
    (hD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : νY.source.X.toSchPseudofunctor.obj T),
      D₂.1.W.objects.prop T s ↔
        D₁.1.W.objects.prop T ((Ψ.app T).toFunctor.obj s)) :
    principalDivisor K X k W hW ν f D₁ =
      principalDivisor K' Y k W' hW' νY
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))) D₂ := by
  classical
  have hD₁ : D₁.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    simpa [hk] using D₁.2.1
  have hD₂ : D₂.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    simpa [hk] using D₂.2.1
  obtain ⟨v₁, U, p₁, hEt₁, hSurj₁, Z, j, hClosed, e₁, hCompat₁, z, hGeneric, _hv₁⟩ :=
    intrinsicValuation_chart_exists K X W k hW ν D₁.1 hD₁
  obtain ⟨hEt₂, hSurj₂, e₂, hCompat₂⟩ :=
    stackDivAnchorModelRetargetChart X Y W W' ν νY Φ Ψ hΦΨ hΨΦ D₁.1 D₂.1 hD
      U p₁ hEt₁ hSurj₁ Z j hClosed e₁ hCompat₁ z hGeneric
  have hg := stackDivAnchorModelRetargetGenericEvaluation X Y ξ ζ hY k hk W hW
    U₀ t₀ ht₀ hts₀ hξ W' hW' U' t' ht' hts' hζ hToStack ν νY Φ Ψ hΦΨ hΨΦ hΦν hΨν f
    D₁.1 D₂.1 U p₁ hEt₁ hSurj₁ Z j hClosed e₁ hCompat₁ z hGeneric hEt₂ hSurj₂ e₂ hCompat₂
  have hspec₁ := (intrinsicValuation_existsUnique K X W k hW ν D₁.1 hD₁).choose_spec.1
    U p₁ hEt₁ hSurj₁ Z j hClosed e₁ hCompat₁ z hGeneric
  have hspec₂ := (intrinsicValuation_existsUnique K' Y W' k hW' νY D₂.1 hD₂).choose_spec.1
    U (p₁.vcomp Φ) hEt₂ hSurj₂ Z j hClosed e₂ hCompat₂ z hGeneric
  have hchoose :
      (intrinsicValuation_existsUnique K X W k hW ν D₁.1 hD₁).choose
          (f : substackFunctionField X W) =
        (intrinsicValuation_existsUnique K' Y W' k hW' νY D₂.1 hD₂).choose
          ((Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) : substackFunctionField Y W') := by
    have h1 := congrFun (congrArg DFunLike.coe hspec₁) (f : substackFunctionField X W)
    have h2 := congrFun (congrArg DFunLike.coe hspec₂)
      ((Units.map
        ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
        (Units.map (RingEquiv.cast
          (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
          (Eq.symm hY)).toMonoidHom
          (Units.map
            ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
            f))) : substackFunctionField Y W')
    have e1 : ((chartRationalPullback X W ν U p₁ hEt₁ hSurj₁ (j z)).comp ν.fieldIso.toRingHom)
          (f : substackFunctionField X W) =
        ((chartRationalPullback Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ (j z)).comp
          νY.fieldIso.toRingHom)
          ((Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) : substackFunctionField Y W') := hg
    rw [h1, h2]
    simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom]
    rw [e1]
  have hord :
      divisorialOrder K X W k hW ν D₁.1 hD₁ (Additive.ofMul f) =
        divisorialOrder K' Y W' k hW' νY D₂.1 hD₂
          (Additive.ofMul
            (Units.map
              ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
              (Units.map (RingEquiv.cast
                (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
                (Eq.symm hY)).toMonoidHom
                (Units.map
                  ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                  f)))) := by
    have hunit : Units.map
        (intrinsicValuation_existsUnique K X W k hW ν D₁.1 hD₁).choose.toMonoidHom f =
      Units.map
        (intrinsicValuation_existsUnique K' Y W' k hW' νY D₂.1 hD₂).choose.toMonoidHom
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))) := by
      apply Units.ext
      exact hchoose
    unfold divisorialOrder
    simp only [MonoidHom.toAdditiveLeft_apply_apply, toMul_ofMul, MonoidHom.comp_apply]
    exact congrArg
      (fun u => Multiplicative.toAdd (WithZero.unitsWithZeroEquiv.toMonoidHom u)) hunit
  unfold principalDivisor
  simp only [Finsupp.mapRange_apply]
  congr 1
  change TauCeti.AlgebraicGeometry.WeilDivisor.coeff _ D₁ =
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff _ D₂
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor,
    TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor]
  change divisorialOrder K X W k hW ν D₁.1 hD₁ (Additive.ofMul f) =
    divisorialOrder K' Y W' k hW' νY D₂.1 hD₂
      (Additive.ofMul
        (Units.map
          ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
          (Units.map (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
            (Eq.symm hY)).toMonoidHom
            (Units.map
              ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
              f))))
  exact hord

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_generic_evaluation_chart_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_generic_evaluation_field_package

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Generic evaluation: on a common divisor chart of two normalization sources related by
`Φ` (a representable étale surjective chart `p₁` with a closed immersion `j : Z ⟶ U`, the
stack of `Z` equivalent to the 2-fibre product of `D₁` with `p₁` with second projection
induced by `j`, and `z` generic on an irreducible component of `Z`, and the same package
over `D₂` for `p₁.vcomp Φ` with the same `j` and `z`), the chart pullback
`chartRationalPullback` of `ν.fieldIso f` and the chart pullback of `νY.fieldIso` applied
to the transport of `f` along the canonical identifications of the function fields of `W`
and `W'` with the function fields at the identified points `ξ`, `ζ` agree in the fraction
field of the stalk at `j z`. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation"]
theorem stackDivAnchorModelRetargetGenericEvaluation {K K' : Type u}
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
    (D₁ : IntegralClosedSubstack ν.source)
    (D₂ : IntegralClosedSubstack νY.source)
    (U : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U) ν.source.X)
    (hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
    (Z : Scheme.{u}) (j : Z ⟶ U) (hClosed : AlgebraicGeometry.IsClosedImmersion j)
    (e₁ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver ν.source D₁.W).left p₁))
    (hCompat₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (φ : (schemeStack Z).toSchPseudofunctor.obj T),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.inclusionOver ν.source D₁.W).left p₁).app T).toFunctor.obj
            ((e₁.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j)
    (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C)
    (hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) (p₁.vcomp Φ))
    (hSurj₂ : IsRepresentableWith (HoldsViaSome @Surjective) (p₁.vcomp Φ))
    (e₂ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (ClosedSubstack.inclusionOver νY.source D₂.W).left (p₁.vcomp Φ)))
    (hCompat₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (φ : (schemeStack Z).toSchPseudofunctor.obj T),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.inclusionOver νY.source D₂.W).left (p₁.vcomp Φ)).app T).toFunctor.obj
            ((e₂.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j) :
    (chartRationalPullback X W ν U p₁ hEt₁ hSurj₁ (j z))
        (ν.fieldIso (f : substackFunctionField X W)) =
      (chartRationalPullback Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ (j z))
        (νY.fieldIso
          ((Units.map
            ((coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose).symm.toMonoidHom
            (Units.map (RingEquiv.cast
              (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z => functionField p.1 p.2)
              (Eq.symm hY)).toMonoidHom
              (Units.map
                ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
                f))) : substackFunctionField Y W')) := by
  classical
  haveI : IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  haveI : IsIntegral (selectedCoarseDenseAffineOpen νY.source νY.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νY.source νY.sourceWhole).2.2
  obtain ⟨Φw, eM, C, pC₁, pC₂, φ, hΦw_incl, hModM, hCommM, hpC₁_open, hpC₂_open,
    hpC₁_dense, hpC₂_dense, hφ_pull, hfield⟩ :=
    stackDivAnchorModelRetargetGenericEvaluationFieldPackage X Y ξ ζ hY k hk W hW
      U₀ t₀ ht₀ hts₀ hξ W' hW' U' t' ht' hts' hζ hToStack ν νY Φ Ψ hΦΨ hΨΦ hΦν hΨν
  have hPull := stackDivAnchorModelRetargetGenericEvaluationChartCompat X Y W W' ν νY Φ Φw
    hΦw_incl eM C pC₁ pC₂ φ hModM hCommM hpC₁_open hpC₂_open hpC₁_dense hpC₂_dense hφ_pull
    U p₁ hEt₁ hSurj₁ hEt₂ hSurj₂ (j z)
  have hval := congrFun (congrArg DFunLike.coe hPull) (ν.fieldIso (f : substackFunctionField X W))
  change (chartRationalPullback Y W' νY U (p₁.vcomp Φ) hEt₂ hSurj₂ (j z))
      (φ (ν.fieldIso (f : substackFunctionField X W))) =
    (chartRationalPullback X W ν U p₁ hEt₁ hSurj₁ (j z)) (ν.fieldIso (f : substackFunctionField X W)) at hval
  rw [hfield (f : substackFunctionField X W)] at hval
  rw [← hval]
  simp

end HodgeAtoms.Stack

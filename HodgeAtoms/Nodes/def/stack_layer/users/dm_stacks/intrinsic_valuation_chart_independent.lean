module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_point
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# Chart-independence of the intrinsic valuation composite

Step of `intrinsic_valuation_exists_unique`: for any two representable étale surjective charts
with divisor charts and generic points as in that lemma, the composites of the field
isomorphism, the chart pullback and `Ring.ordFrac` agree as monoid-with-zero homomorphisms
`κ(W) →*₀ ℤᵐ⁰`.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- With the data of `intrinsicValuation_existsUnique` (`K`, `X`, `W`, `k`, `hW`, `N`, `D`, `hD`),
for any two chart instances (representable étale surjective charts `p₁ : h_U₁ ⟶ S` and
`p₂ : h_U₂ ⟶ S` with closed immersions `j₁ : Z₁ ⟶ U₁` and `j₂ : Z₂ ⟶ U₂`, equivalences
`h_Zᵢ ≃ D ×_S h_Uᵢ` over `h_Uᵢ`, and points `zᵢ` generic in irreducible components of `Zᵢ`),
the composites of the field isomorphism, the chart pullbacks to `Frac(O_{Uᵢ,jᵢ(zᵢ)})` and the
orders `Ring.ordFrac` in the discrete valuation rings `O_{Uᵢ,jᵢ(zᵢ)}` are equal. -/
@[blueprint "def.stack_layer.users.dm_stacks.intrinsic_valuation_chart_independent"]
theorem intrinsicValuation_chart_independent (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
    ∀ (U₁ : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U₁) N.source.X)
      (hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
      (hSurj₁ : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
      (Z₁ : Scheme.{u}) (j₁ : Z₁ ⟶ U₁) (hClosed₁ : AlgebraicGeometry.IsClosedImmersion j₁)
      (e₁ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z₁).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source D.W).left p₁))
      (hCompat₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z₁).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source D.W).left p₁).app T).toFunctor.obj
              ((e₁.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j₁)
      (z₁ : Z₁) (hGeneric₁ : ∃ C ∈ irreducibleComponents Z₁, IsGenericPoint z₁ C)
      (U₂ : Scheme.{u}) (p₂ : StackInGroupoids.Hom (schemeStack U₂) N.source.X)
      (hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) p₂)
      (hSurj₂ : IsRepresentableWith (HoldsViaSome @Surjective) p₂)
      (Z₂ : Scheme.{u}) (j₂ : Z₂ ⟶ U₂) (hClosed₂ : AlgebraicGeometry.IsClosedImmersion j₂)
      (e₂ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z₂).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source D.W).left p₂))
      (hCompat₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z₂).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source D.W).left p₂).app T).toFunctor.obj
              ((e₂.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j₂)
      (z₂ : Z₂) (hGeneric₂ : ∃ C ∈ irreducibleComponents Z₂, IsGenericPoint z₂ C),
      (let A₁ := U₁.presheaf.stalk (j₁ z₁)
       let hIndex₁ := integerDimensionIndex X N.source W D k hW hD
       let hLocal₁ := chart_local_dvr K X k.toNat W hIndex₁.2.1 N D hIndex₁.2.2 U₁ p₁ hEt₁ hSurj₁
         Z₁ j₁ hClosed₁ e₁ hCompat₁ z₁ hGeneric₁
       letI : IsDomain A₁ := Classical.choose hLocal₁
       letI : IsDiscreteValuationRing A₁ := Classical.choose_spec hLocal₁
       MonoidWithZeroHom.comp (Ring.ordFrac A₁)
         (RingHom.toMonoidWithZeroHom
           ((chartRationalPullback X W N U₁ p₁ hEt₁ hSurj₁ (j₁ z₁)).comp
             N.fieldIso.toRingHom) : substackFunctionField X W →*₀ FractionRing A₁)) =
      (let A₂ := U₂.presheaf.stalk (j₂ z₂)
       let hIndex₂ := integerDimensionIndex X N.source W D k hW hD
       let hLocal₂ := chart_local_dvr K X k.toNat W hIndex₂.2.1 N D hIndex₂.2.2 U₂ p₂ hEt₂ hSurj₂
         Z₂ j₂ hClosed₂ e₂ hCompat₂ z₂ hGeneric₂
       letI : IsDomain A₂ := Classical.choose hLocal₂
       letI : IsDiscreteValuationRing A₂ := Classical.choose_spec hLocal₂
       MonoidWithZeroHom.comp (Ring.ordFrac A₂)
         (RingHom.toMonoidWithZeroHom
           ((chartRationalPullback X W N U₂ p₂ hEt₂ hSurj₂ (j₂ z₂)).comp
             N.fieldIso.toRingHom) : substackFunctionField X W →*₀ FractionRing A₂)) := by
  intro U₁ p₁ hEt₁ hSurj₁ Z₁ j₁ hClosed₁ e₁ hCompat₁ z₁ hGeneric₁
    U₂ p₂ hEt₂ hSurj₂ Z₂ j₂ hClosed₂ e₂ hCompat₂ z₂ hGeneric₂
  dsimp only
  -- Both chart points have the same image in `|S|` (child lemma).
  have hpt : StackPoints.ofScheme p₁ (j₁ z₁) = StackPoints.ofScheme p₂ (j₂ z₂) :=
    chartDivisorGenericPoint_eq X W N D U₁ p₁ hEt₁ Z₁ j₁ hClosed₁ e₁ hCompat₁ z₁ hGeneric₁
      U₂ p₂ hEt₂ Z₂ j₂ hClosed₂ e₂ hCompat₂ z₂ hGeneric₂
  -- A common pointed étale refinement of the two charts.
  obtain ⟨V, a₁, a₂, v, r, ha₁, ha₂, hv₁, hv₂, hr₁, hr₂⟩ :=
    pointedEtaleChartRefinement p₁ p₂ hEt₁ hEt₂
      (j₁ z₁) (j₂ z₂) hpt
  -- The stalks are domains and discrete valuation rings.
  have hIndex := integerDimensionIndex X N.source W D k hW hD
  have hLocal₁ := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2 U₁ p₁ hEt₁ hSurj₁
    Z₁ j₁ hClosed₁ e₁ hCompat₁ z₁ hGeneric₁
  have hLocal₂ := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2 U₂ p₂ hEt₂ hSurj₂
    Z₂ j₂ hClosed₂ e₂ hCompat₂ z₂ hGeneric₂
  have : IsDomain (U₁.presheaf.stalk (j₁ z₁)) := Classical.choose hLocal₁
  have : IsDiscreteValuationRing (U₁.presheaf.stalk (j₁ z₁)) := Classical.choose_spec hLocal₁
  have : IsDomain (U₂.presheaf.stalk (j₂ z₂)) := Classical.choose hLocal₂
  have : IsDiscreteValuationRing (U₂.presheaf.stalk (j₂ z₂)) := Classical.choose_spec hLocal₂
  -- The valuations on `κ(S)` agree (child lemma); compose with the field isomorphism.
  have hS := chartValuation_eq_of_commonRefinement X W N U₁ p₁ hEt₁ hSurj₁ (j₁ z₁)
    U₂ p₂ hEt₂ hSurj₂ (j₂ z₂) V a₁ a₂ v r ha₁ ha₂ hv₁ hv₂ hr₁ hr₂
  ext f
  exact DFunLike.congr_fun hS (N.fieldIso f)

end HodgeAtoms.Stack.IntegralSubstack

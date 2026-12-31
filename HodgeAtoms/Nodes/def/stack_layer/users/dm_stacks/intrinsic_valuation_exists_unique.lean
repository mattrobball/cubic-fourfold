module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_independent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.child1
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# The order of vanishing along a divisor of a normalization

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`intrinsicValuation_existsUnique` (stated there over `Spec ℂ` at universe 0). Nothing in it uses
the complex numbers; the field base is the one `chart_local_dvr` needs (over a field the local
rings at generic points of codimension-one substacks are discrete valuation rings).
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `K` be a field, `X` a stack over `K`, `k` an integer, `W` an integral closed substack of
`X` of dimension `k + 1`, `N` a normalization datum of `W` with source `S` and field isomorphism
`κ(W) ≃ κ(S)`, and `D` an integral closed substack of `S` of dimension `k` (integer dimensions read
in `WithBot ℕ∞`: the natural value for nonnegative integers, `⊥` for negative ones). There is a
unique monoid-with-zero homomorphism `v_D : κ(W) →*₀ ℤᵐ⁰` such that for every representable étale
surjective chart `p : h_U ⟶ S`, every closed immersion `j : Z ⟶ U` with an equivalence
`h_Z ≃ D ×_S h_U` over `h_U`, and every point `z` generic in an irreducible component of `Z`,
`v_D` is the composite of the field isomorphism, the chart pullback `κ(S) → Frac(O_{U,j(z)})` and
Mathlib's order `Ring.ordFrac` of the discrete valuation ring `O_{U,j(z)}`. -/
@[blueprint "def.stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique"]
theorem intrinsicValuation_existsUnique (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
    ∃! v : substackFunctionField X W →*₀ ℤᵐ⁰,
      ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
        (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
        (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
        (Z : Scheme.{u}) (j : Z ⟶ U) (hClosed : AlgebraicGeometry.IsClosedImmersion j)
        (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
          (schemeStack Z).toSchPseudofunctor
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source D.W).left p))
        (hCompat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (φ : (schemeStack Z).toSchPseudofunctor.obj T),
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (ClosedSubstack.inclusionOver N.source D.W).left p).app T).toFunctor.obj
                ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j)
        (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C),
        let A := U.presheaf.stalk (j z)
        let hIndex := integerDimensionIndex X N.source W D k hW hD
        let hLocal := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2 U p hEt hSurj
          Z j hClosed e hCompat z hGeneric
        letI : IsDomain A := Classical.choose hLocal
        letI : IsDiscreteValuationRing A := Classical.choose_spec hLocal
        v = MonoidWithZeroHom.comp (Ring.ordFrac A)
          (RingHom.toMonoidWithZeroHom
            ((chartRationalPullback X W N U p hEt hSurj (j z)).comp
              N.fieldIso.toRingHom) : substackFunctionField X W →*₀ FractionRing A) := by
  obtain ⟨v, U₀, p₀, hEt₀, hSurj₀, Z₀, j₀, hClosed₀, e₀, hCompat₀, z₀, hGeneric₀, hv⟩ :=
    intrinsicValuation_chart_exists K X W k hW N D hD
  refine ⟨v, ?_, ?_⟩
  · intro U p hEt hSurj Z j hClosed e hCompat z hGeneric
    exact hv.trans
      (intrinsicValuation_chart_independent K X W k hW N D hD
        U₀ p₀ hEt₀ hSurj₀ Z₀ j₀ hClosed₀ e₀ hCompat₀ z₀ hGeneric₀
        U p hEt hSurj Z j hClosed e hCompat z hGeneric)
  · intro v' hv'
    exact (hv' U₀ p₀ hEt₀ hSurj₀ Z₀ j₀ hClosed₀ e₀ hCompat₀ z₀ hGeneric₀).trans hv.symm

end HodgeAtoms.Stack.IntegralSubstack

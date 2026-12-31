module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.child1
public import Mathlib.RingTheory.OrderOfVanishing.Basic

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.Data.Int.Interval

/-!
# Existence of one chart instance for the intrinsic valuation

Step of `intrinsic_valuation_exists_unique`: there is at least one representable étale
surjective chart `p : h_U ⟶ S` with a closed-immersion divisor chart `Z ⟶ U` over `D` and a
point `z` generic in an irreducible component of `Z`. The witness `v` is the composite of the
field isomorphism, the chart pullback and `Ring.ordFrac` for this instance.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- With the data of `intrinsicValuation_existsUnique` (`K`, `X`, `W`, `k`, `hW`, `N`, `D`, `hD`),
there is a monoid-with-zero homomorphism `v : κ(W) →*₀ ℤᵐ⁰`, a representable étale surjective
chart `p : h_U ⟶ S`, a closed immersion `j : Z ⟶ U` with an equivalence
`h_Z ≃ D ×_S h_U` over `h_U`, and a point `z` generic in an irreducible component of `Z`, such
that `v` is the composite of the field isomorphism, the chart pullback to
`Frac(O_{U,j(z)})` and `Ring.ordFrac` of the discrete valuation ring `O_{U,j(z)}`. -/
@[blueprint "def.stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists"]
theorem intrinsicValuation_chart_exists (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
    ∃ v : substackFunctionField X W →*₀ ℤᵐ⁰,
      ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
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
  -- an étale surjective atlas of `S`
  obtain ⟨U, p, hEt, hSurj⟩ := N.sourceWhole.isDeligneMumford.exists_etale_atlas
  have hD' : D.dimension ≠ ⊥ := by
    rw [(integerDimensionIndex X N.source W D k hW hD).2.2]
    simp
  obtain ⟨Z, j, hClosed, e, hCompat, z, hGeneric⟩ :=
    exists_closed_atlas_genericPoint N.source D hD' U p hEt hSurj
  exact ⟨_, U, p, hEt, hSurj, Z, j, hClosed, e, hCompat, z, hGeneric, rfl⟩

end HodgeAtoms.Stack.IntegralSubstack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_uniformizer_trdeg_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_uniformizer_function_field_trdeg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_uniformizer_stalk_trdeg_le
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Geometric step: in one of the étale charts reaching the divisor `D`, a uniformizer
of the discrete valuation ring at the generic point of the divisor chart is algebraic
over the function field of `W` through the chart pullback. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_nonzero_order_chart_uniformizer_algebraic"]
theorem divisorialOrder_chart_uniformizer_algebraic (K : Type u) [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (k : ℤ) (hk : 0 ≤ k)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X W) (D : IntegralClosedSubstack N.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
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
      (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C)
      (_ : IsDomain (U.presheaf.stalk (j z)))
      (_ : IsDiscreteValuationRing (U.presheaf.stalk (j z)))
      (ϖ : U.presheaf.stalk (j z)), Irreducible ϖ ∧
        ∃ q : Polynomial (substackFunctionField X W), q ≠ 0 ∧
          Polynomial.eval₂
            ((chartRationalPullback X W N U p hEt hSurj (j z)).comp
              N.fieldIso.toRingHom)
            (algebraMap (U.presheaf.stalk (j z))
              (FractionRing (U.presheaf.stalk (j z))) ϖ) q = 0 := by
  -- an étale surjective atlas of `S`, reaching `D` at a generic point of a component of `Z`
  obtain ⟨U, p, hEt, hSurj⟩ := N.sourceWhole.isDeligneMumford.exists_etale_atlas
  have hD' : D.dimension ≠ ⊥ := by
    rw [(integerDimensionIndex X N.source W D k hW hD).2.2]
    simp
  obtain ⟨Z, j, hClosed, e, hCompat, z, hz⟩ :=
    exists_closed_atlas_genericPoint N.source D hD' U p hEt hSurj
  let hIndex := integerDimensionIndex X N.source W D k hW hD
  let hDvr := chart_local_dvr K X k.toNat W hIndex.2.1 N D hIndex.2.2
    U p hEt hSurj Z j hClosed e hCompat z hz
  letI : IsDomain (U.presheaf.stalk (j z)) := hDvr.choose
  letI : IsDiscreteValuationRing (U.presheaf.stalk (j z)) := hDvr.choose_spec
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := U.presheaf.stalk (j z))
  -- the function field of `W` is a field, with the canonical `K`-action of transcendence
  -- degree `k + 1`, transported to the fraction ring of the chart stalk
  letI : IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  have hfieldW : IsField (substackFunctionField X W) := by
    change IsField (selectedCoarseDenseAffineOpen X W).2.2.1.functionField
    exact Field.toIsField _
  have : Nontrivial (substackFunctionField X W) := by
    change Nontrivial (selectedCoarseDenseAffineOpen X W).2.2.1.functionField
    infer_instance
  have : NoZeroDivisors (substackFunctionField X W) := by
    change NoZeroDivisors (selectedCoarseDenseAffineOpen X W).2.2.1.functionField
    infer_instance
  obtain ⟨ιF, hιFcanon, htrdegF⟩ :=
    substackFunctionField_canonical_trdeg_eq K W k hk hW
  obtain ⟨ιL, hιL, htrdegL⟩ :=
    chartFractionRing_trdeg_le_and_compat K W k hk hW N U p hEt hSurj (j z) ιF hιFcanon
  let σ : substackFunctionField X W →+* FractionRing (U.presheaf.stalk (j z)) :=
    (chartRationalPullback X W N U p hEt hSurj (j z)).comp N.fieldIso.toRingHom
  letI : Algebra K (substackFunctionField X W) := ιF.toAlgebra
  letI : Algebra K (FractionRing (U.presheaf.stalk (j z))) := ιL.toAlgebra
  letI : Algebra (substackFunctionField X W) (FractionRing (U.presheaf.stalk (j z))) :=
    σ.toAlgebra
  haveI : IsScalarTower K (substackFunctionField X W)
      (FractionRing (U.presheaf.stalk (j z))) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    simp only [RingHom.algebraMap_toAlgebra]
    rw [hιL]
    rfl
  -- injectivity of the ring homs from fields, giving the faithful actions for `algebraic_of_trdeg_le`
  have hinj_of_isField : ∀ {F L : Type u} [CommRing F] [CommRing L] [Nontrivial L]
      (hF : IsField F) (f : F →+* L), Function.Injective f := by
    intro F L _ _ _ hF f a b hab
    by_contra hne
    have h1 : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h2 : IsUnit (a - b) := by
      obtain ⟨c, hc⟩ := hF.mul_inv_cancel (sub_ne_zero.mpr hne)
      exact ⟨Units.mkOfMulEqOne _ _ hc, rfl⟩
    have h3 : IsUnit (f (a - b)) := h2.map f
    rw [h1] at h3
    exact not_isUnit_zero h3
  haveI : FaithfulSMul K (substackFunctionField X W) :=
    ⟨fun {a b} h => by
      have h1 := h (1 : substackFunctionField X W)
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] at h1
      exact (hinj_of_isField (Field.toIsField K) ιF) h1⟩
  haveI : FaithfulSMul K (FractionRing (U.presheaf.stalk (j z))) :=
    ⟨fun {a b} h => by
      have h1 := h (1 : FractionRing (U.presheaf.stalk (j z)))
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] at h1
      exact (hinj_of_isField (Field.toIsField K) ιL) h1⟩
  haveI : FaithfulSMul (substackFunctionField X W) (FractionRing (U.presheaf.stalk (j z))) :=
    ⟨fun {a b} h => by
      have h1 := h (1 : FractionRing (U.presheaf.stalk (j z)))
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] at h1
      exact (hinj_of_isField hfieldW σ) h1⟩
  have halg : IsAlgebraic (substackFunctionField X W)
      (algebraMap (U.presheaf.stalk (j z)) (FractionRing (U.presheaf.stalk (j z))) ϖ) :=
    algebraic_of_trdeg_le
      (by rw [htrdegF]; exact Cardinal.natCast_lt_aleph0)
      (by rw [htrdegF]; exact htrdegL) _
  obtain ⟨q, hq0, hqe⟩ := halg
  refine ⟨U, p, hEt, hSurj, Z, j, hClosed, e, hCompat, z, hz,
    hDvr.choose, hDvr.choose_spec, ϖ, hϖ, q, hq0, ?_⟩
  have hqe' : Polynomial.eval₂ σ
      (algebraMap (U.presheaf.stalk (j z)) (FractionRing (U.presheaf.stalk (j z))) ϖ) q = 0 := by
    simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hqe
  exact hqe'

end HodgeAtoms.Stack.IntegralSubstack

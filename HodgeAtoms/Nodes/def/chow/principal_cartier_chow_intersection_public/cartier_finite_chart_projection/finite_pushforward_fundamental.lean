module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs
public import TauCeti.AlgebraicGeometry.ResidueDegree
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropCycles
import StacksFrontier.AlgebraicGeometry.Chow.DominantPrimeCycle
import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.CycleIdentity
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SeparableMultiplicityOne
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.SpecializationLift
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinCompletedCap

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite map of reduced schemes of dimension at most `k` whose degree at
every generic point of the target of dimension `k` is `N` pushes the
fundamental `k`-cycle to `N` times the fundamental `k`-cycle. -/
@[blueprint "finite_pushforward_fundamental"]
theorem finite_pushforward_fundamental {K : Type u} [Field K]
    {P A : Scheme.{u}} (pA : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pA]
    (f : P ⟶ A) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.IsProper f]
    [AlgebraicGeometry.IsReduced P] [AlgebraicGeometry.IsReduced A]
    [IsLocallyNoetherian P] [IsLocallyNoetherian A] (k : ℤ) (N : ℕ)
    (hdimA : Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K) pA ≤
      (k : WithBotTop ℤ))
    (hdimP : Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K) (f ≫ pA) ≤
      (k : WithBotTop ℤ))
    (hdeg : ∀ α ∈ genericPoints A,
      (∑ᶠ x ∈ {x : P | f.base x = α}, AlgebraicGeometry.Scheme.Hom.residueDegree f x) = N) :
    Stacks.Chow.properPushforward (Stacks.Chow.fieldChowSituation K)
        (f ≫ pA) pA f rfl k
        (Stacks.Chow.cycleAssociatedToClosedSubscheme
          (Stacks.Chow.fieldChowSituation K) (f ≫ pA)
          (⊥ : P.IdealSheafData).subschemeι k) =
      (N : ℤ) • Stacks.Chow.cycleAssociatedToClosedSubscheme
        (Stacks.Chow.fieldChowSituation K) pA (⊥ : A.IdealSheafData).subschemeι k := by
  classical
  have hfund : ∀ {T : Scheme.{u}} [AlgebraicGeometry.IsReduced T] [IsLocallyNoetherian T]
      (pT : T ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pT],
      Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation K) pT ≤
        (k : WithBotTop ℤ) → ∀ x : T,
      Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation K).dimensionFunction pT x = k →
      (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation K) pT
        (⊥ : T.IdealSheafData).subschemeι k).val x = 1 := by
    intro T _ _ pT _ hdim x hx
    have hxgen : x ∈ genericPoints T := by
      refine Stacks.Chow.mem_genericPoints_of_relativeDimension_eq
        (Stacks.Chow.fieldChowSituation K) pT (k := k - 1) ?_ ?_
      · rw [sub_add_cancel]; exact hdim
      · rw [sub_add_cancel]; exact hx
    haveI : CategoryTheory.IsIso (⊥ : T.IdealSheafData).subschemeι :=
      (AlgebraicGeometry.Scheme.isIso_subschemeι_iff_eq_bot ⊥).mpr rfl
    set i := (⊥ : T.IdealSheafData).subschemeι with hi
    have hix : i.base ((inv i).base x) = x := by
      change ((inv i) ≫ i).base x = x
      rw [IsIso.inv_hom_id]
      rfl
    have hξ : (inv i).base x ∈ genericPoints (⊥ : T.IdealSheafData).subscheme := by
      have e := (asIso (i.stalkMap ((inv i).base x))).commRingCatIsoToRingEquiv
      have h1 := ringKrullDim_eq_of_ringEquiv e
      rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight,
        AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, hix,
        (Stacks.Chow.mem_genericPoints_iff_coheight_eq_zero x).mp hxgen] at h1
      refine (Stacks.Chow.mem_genericPoints_iff_coheight_eq_zero _).mpr ?_
      exact_mod_cast h1.symm
    haveI : AlgebraicGeometry.IsReduced (⊥ : T.IdealSheafData).subscheme :=
      AlgebraicGeometry.isReduced_of_isOpenImmersion i
    have h := Stacks.Chow.cycleAssociatedToClosedSubscheme_apply
      (Stacks.Chow.fieldChowSituation K) pT i k ⟨_, hξ⟩
      (by change Stacks.Chow.relativeDimension _ pT (i.base ((inv i).base x)) = k
          rw [hix]; exact hx)
    change (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation K) pT
      i k).val (i.base ((inv i).base x)) = _ at h
    rw [hix] at h
    rw [h, Stacks.Chow.componentMultiplicity_eq_one_of_isReduced i ⟨_, hξ⟩]
  apply Subtype.ext
  ext y
  rw [AddSubgroup.coe_zsmul, Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hy : Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation K).dimensionFunction pA y = k
  · rw [Stacks.Chow.properPushforward_apply_of_relativeDimension_eq
      (Stacks.Chow.fieldChowSituation K) (f ≫ pA) pA f rfl k _ y hy]
    have hygen : y ∈ genericPoints A := by
      refine Stacks.Chow.mem_genericPoints_of_relativeDimension_eq
        (Stacks.Chow.fieldChowSituation K) pA (k := k - 1) ?_ ?_
      · rw [sub_add_cancel]; exact hdimA
      · rw [sub_add_cancel]; exact hy
    rw [hfund pA hdimA y hy, mul_one, ← hdeg y hygen]
    have hfin : ({x : P | f.base x = y} : Set P).Finite :=
      f.finite_preimage_singleton y
    rw [Nat.cast_finsum_mem hfin]
    refine finsum_mem_congr rfl fun x hx => ?_
    have hxy : f.base x = y := hx
    have hres : letI := (f.residueFieldMap x).hom.toAlgebra
        Module.Finite (A.residueField (f.base x)) (P.residueField x) :=
      Stacks.AlgebraicGeometry.residueField_finite_of_locallyQuasiFinite f x
    have hxk : Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation K).dimensionFunction (f ≫ pA) x = k := by
      rw [Stacks.Chow.relativeDimension_eq_of_finite_residueField _ pA f x hres, hxy]
      exact hy
    rw [hfund (f ≫ pA) hdimP x hxk, one_mul]
  · have hzero : ∀ c : Stacks.Chow.CycleGroup (Stacks.Chow.fieldChowSituation K) pA k,
        c.val y = 0 := by
      intro c
      by_contra hc
      exact hy ((Stacks.Chow.mem_cyclesOfDimension_iff_forall_point
        (Stacks.Chow.fieldChowSituation K) pA k c.val).mp c.property y hc)
    rw [hzero, hzero, mul_zero]

end HodgeAtoms.Stack

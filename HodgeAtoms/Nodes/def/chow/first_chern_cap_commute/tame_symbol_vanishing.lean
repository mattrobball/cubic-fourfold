module

import HodgeAtoms.Nodes.def.chow.first_chern_cap_commute.tame_symbol
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal

import HodgeAtoms.Nodes.Concepts.kresch_divisor_intersection_residue
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm
import HodgeAtoms.Nodes.def.chow.pushforward_div_dimension_drop
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.tame_symbol_public.tameSymbolTerm
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.coheight_one
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Finiteness.Quotient
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Vanishing of the tame symbol sum at codimension-two points

For a normal integral scheme `X` locally of finite type over a field `k` and a point `z : X` of
codimension two (`Order.coheight z = 2`), the tame symbol sum
`tameSymbolSum (X.presheaf.stalk z) f g` vanishes for all nonzero rational functions `f, g`.

We prove this in three steps:
1. Transport `tameSymbolSum` across ring isomorphisms (`tameSymbolSum_eq_of_ringEquiv`).
2. Prove vanishing on a 2-dimensional affine normal `K`-variety `Spec R` at a closed point `q` of
   height two by strong induction on the common-order measure, blowing up `(a₀, b₀)` and
   normalizing.
3. Reduce general `X` to the 2-dimensional case by localizing an affine neighborhood `Spec R` at
   `k[T₀] \ {0}` for a maximal algebraically independent subset `T₀` of algebra generators of `R`
   over `k` in `κ(z)`.
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Chow.FirstChernCapCommute

/-- Transport the tame symbol sum across a ring isomorphism `e : A ≃+* B` and a compatible
isomorphism `eFrac : FractionRing A ≃+* FractionRing B`. -/
theorem tameSymbolSum_eq_of_ringEquiv {A B : Type u}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Ring.KrullDimLE 2 A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Ring.KrullDimLE 2 B]
    (e : A ≃+* B) (eFrac : FractionRing A ≃+* FractionRing B)
    (hcomm : ∀ a : A, eFrac (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (e a))
    (f g : (FractionRing A)ˣ) :
    tameSymbolSum B (Units.map eFrac.toMonoidHom f) (Units.map eFrac.toMonoidHom g) =
      tameSymbolSum A f g := by
  have hmap_eq_comap : ∀ (p : Ideal A), Ideal.map (e : A →+* B) p = Ideal.comap (e.symm : B →+* A) p := by
    intro p
    ext b
    rw [Ideal.mem_map_iff_of_surjective (e : A →+* B) e.surjective, Ideal.mem_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hb
      exact ⟨e.symm b, hb, e.apply_symm_apply b⟩
  have hht : ∀ (p : Ideal A), (Ideal.map (e : A →+* B) p).height = p.height := by
    intro p
    rw [hmap_eq_comap p]
    exact RingEquiv.height_comap e.symm p
  have hmap_symm_map : ∀ (p : Ideal A),
      Ideal.map (e.symm : B →+* A) (Ideal.map (e : A →+* B) p) = p := by
    intro p
    rw [Ideal.map_map]
    have hcomp : (e.symm : B →+* A).comp (e : A →+* B) = RingHom.id A := by ext a; simp
    rw [hcomp, Ideal.map_id]
  have hmap_map_symm : ∀ (q : Ideal B),
      Ideal.map (e : A →+* B) (Ideal.map (e.symm : B →+* A) q) = q := by
    intro q
    rw [Ideal.map_map]
    have hcomp : (e : A →+* B).comp (e.symm : B →+* A) = RingHom.id B := by ext b; simp
    rw [hcomp, Ideal.map_id]
  let ePrime : {p : Ideal A // p.IsPrime ∧ p.height = 1} ≃
      {q : Ideal B // q.IsPrime ∧ q.height = 1} :=
    { toFun := fun p =>
        have : p.1.IsPrime := p.2.1
        ⟨Ideal.map (e : A →+* B) p.1, Ideal.map_isPrime_of_equiv e, (hht p.1).trans p.2.2⟩
      invFun := fun q =>
        have : q.1.IsPrime := q.2.1
        ⟨Ideal.map (e.symm : B →+* A) q.1, Ideal.map_isPrime_of_equiv e.symm, by
          rw [← hht (Ideal.map (e.symm : B →+* A) q.1), hmap_map_symm q.1, q.2.2]⟩
      left_inv := fun p => Subtype.ext (hmap_symm_map p.1)
      right_inv := fun q => Subtype.ext (hmap_map_symm q.1) }
  rw [tameSymbolSum_eq_subtype, tameSymbolSum_eq_subtype, ← finsum_comp_equiv ePrime]
  refine finsum_congr fun p => ?_
  have : p.1.IsPrime := p.2.1
  let q := (ePrime p).1
  have : q.IsPrime := (ePrime p).2.1
  have hq : q.height = 1 := (ePrime p).2.2
  have hS : p.1.primeCompl.map e.toMonoidHom = q.primeCompl := by
    ext b
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, q, ePrime, Equiv.coe_fn_mk,
      Ideal.mem_map_iff_of_surjective (e : A →+* B) e.surjective]
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨a', ha', heq⟩
      exact ha (e.injective heq ▸ ha')
    · intro hb
      exact ⟨e.symm b, fun h => hb ⟨e.symm b, h, e.apply_symm_apply b⟩, e.apply_symm_apply b⟩
  let eLoc : Localization.AtPrime p.1 ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p.1) (Localization.AtPrime q) e hS
  have : IsDiscreteValuationRing (Localization.AtPrime p.1) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p.2.2 _
  have : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hq _
  let : Algebra (Localization.AtPrime p.1) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p.1) (FractionRing A)
      p.1.primeCompl (nonZeroDivisors A) p.1.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p.1) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p.1)
      (FractionRing A) p.1.primeCompl (nonZeroDivisors A) p.1.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p.1) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.1.primeCompl _ _
  let : Algebra (Localization.AtPrime q) (FractionRing B) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime q) (FractionRing B)
      q.primeCompl (nonZeroDivisors B) q.primeCompl_le_nonZeroDivisors
  have : IsScalarTower B (Localization.AtPrime q) (FractionRing B) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime q)
      (FractionRing B) q.primeCompl (nonZeroDivisors B) q.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime q) (FractionRing B) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ _
  have hcommLoc : ∀ x : Localization.AtPrime p.1,
      eFrac (algebraMap (Localization.AtPrime p.1) (FractionRing A) x) =
        algebraMap (Localization.AtPrime q) (FractionRing B) (eLoc x) := by
    intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.1.primeCompl x
    dsimp only
    have heLoc_a : eLoc (algebraMap A (Localization.AtPrime p.1) a) =
        algebraMap B (Localization.AtPrime q) (e a) :=
      IsLocalization.ringEquivOfRingEquiv_eq hS a
    have heLoc_s : eLoc (algebraMap A (Localization.AtPrime p.1) s.1) =
        algebraMap B (Localization.AtPrime q) (e s.1) :=
      IsLocalization.ringEquivOfRingEquiv_eq hS s.1
    have h0 : algebraMap B (FractionRing B) (e s.1) ≠ 0 := by
      intro h0
      have := IsFractionRing.injective B (FractionRing B) (h0.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero (p.1.primeCompl_le_nonZeroDivisors s.2)
        (e.injective (this.trans (map_zero e).symm))
    apply mul_left_cancel₀ h0
    calc algebraMap B (FractionRing B) (e s.1) *
          eFrac (algebraMap (Localization.AtPrime p.1) (FractionRing A)
            (IsLocalization.mk' (Localization.AtPrime p.1) a s))
        = eFrac (algebraMap A (FractionRing A) s.1) *
          eFrac (algebraMap (Localization.AtPrime p.1) (FractionRing A)
            (IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by rw [hcomm s.1]
      _ = eFrac (algebraMap (Localization.AtPrime p.1) (FractionRing A)
            (algebraMap A (Localization.AtPrime p.1) s.1 *
              IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by
          rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1) (FractionRing A),
            ← map_mul, ← map_mul]
      _ = eFrac (algebraMap A (FractionRing A) a) := by
          rw [IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p.1)]
      _ = algebraMap B (FractionRing B) (e a) := hcomm a
      _ = algebraMap (Localization.AtPrime q) (FractionRing B)
            (eLoc (algebraMap A (Localization.AtPrime p.1) s.1 *
              IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by
          rw [IsLocalization.mk'_spec', heLoc_a,
            ← IsScalarTower.algebraMap_apply B (Localization.AtPrime q)]
      _ = algebraMap B (FractionRing B) (e s.1) *
            algebraMap (Localization.AtPrime q) (FractionRing B)
              (eLoc (IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by
          rw [map_mul, map_mul, heLoc_s,
            ← IsScalarTower.algebraMap_apply B (Localization.AtPrime q)]
  obtain ⟨u, hu, -⟩ := existsUnique_unit_tameRatio A p.1 p.2.2 f g
  have hord_f : Ring.ordFrac (Localization.AtPrime q) (eFrac (f : FractionRing A)) =
      Ring.ordFrac (Localization.AtPrime p.1) (f : FractionRing A) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eLoc eFrac.toRingHom hcommLoc (f : FractionRing A)
  have hord_g : Ring.ordFrac (Localization.AtPrime q) (eFrac (g : FractionRing A)) =
      Ring.ordFrac (Localization.AtPrime p.1) (g : FractionRing A) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eLoc eFrac.toRingHom hcommLoc (g : FractionRing A)
  have hu' : algebraMap (Localization.AtPrime q) (FractionRing B)
        ((Units.map eLoc.toMonoidHom u : (Localization.AtPrime q)ˣ) : Localization.AtPrime q) =
      ((Units.map eFrac.toMonoidHom g : (FractionRing B)ˣ) : FractionRing B) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime q)
          ((Units.map eFrac.toMonoidHom f : (FractionRing B)ˣ) : FractionRing B)) /
      ((Units.map eFrac.toMonoidHom f : (FractionRing B)ˣ) : FractionRing B) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime q)
          ((Units.map eFrac.toMonoidHom g : (FractionRing B)ˣ) : FractionRing B)) := by
    change algebraMap (Localization.AtPrime q) (FractionRing B) (eLoc u.val) =
      (eFrac (g : FractionRing A)) ^ WithZero.log (Ring.ordFrac (Localization.AtPrime q) (eFrac (f : FractionRing A))) /
      (eFrac (f : FractionRing A)) ^ WithZero.log (Ring.ordFrac (Localization.AtPrime q) (eFrac (g : FractionRing A)))
    rw [hord_f, hord_g, ← hcommLoc u.val, hu, map_div₀, map_zpow₀, map_zpow₀]
  rw [tameSymbolTerm_eq_of_eq B q hq _ _ (Units.map eLoc.toMonoidHom u) hu',
    tameSymbolTerm_eq_of_eq A p.1 p.2.2 f g u hu]
  have : IsNoetherianRing (A ⧸ p.1) :=
    isNoetherianRing_of_surjective A (A ⧸ p.1) (Ideal.Quotient.mk p.1) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (B ⧸ q) :=
    isNoetherianRing_of_surjective B (B ⧸ q) (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p.1) := krullDimLE_one_quotient_of_height_eq_one A p.1 p.2.2
  have : Ring.KrullDimLE 1 (B ⧸ q) := krullDimLE_one_quotient_of_height_eq_one B q hq
  let eQuot : (A ⧸ p.1) ≃+* (B ⧸ q) :=
    Ideal.quotientEquiv p.1 q e (by simp [q, ePrime])
  have hNZD_q : (nonZeroDivisors (A ⧸ p.1)).map eQuot.toMonoidHom = nonZeroDivisors (B ⧸ q) := by
    ext x
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun h => ha (eQuot.injective (h.trans (map_zero eQuot).symm))
    · intro hx
      exact ⟨eQuot.symm x, fun h => hx (by simpa using congrArg eQuot h), eQuot.apply_symm_apply x⟩
  let eRes : p.1.ResidueField ≃+* q.ResidueField :=
    IsLocalization.ringEquivOfRingEquiv p.1.ResidueField q.ResidueField eQuot hNZD_q
  have hcommRes : ∀ x : A ⧸ p.1,
      eRes (algebraMap (A ⧸ p.1) p.1.ResidueField x) =
        algebraMap (B ⧸ q) q.ResidueField (eQuot x) := fun x =>
    IsLocalization.ringEquivOfRingEquiv_eq hNZD_q x
  have hres_eq : IsLocalRing.residue (Localization.AtPrime q) (eLoc u.val) =
      eRes (IsLocalRing.residue (Localization.AtPrime p.1) u.val) := by
    obtain ⟨⟨a, s⟩, hu_mk⟩ := IsLocalization.mk'_surjective p.1.primeCompl u.val
    dsimp only at hu_mk
    rw [← hu_mk]
    have hsA : IsLocalRing.residue (Localization.AtPrime p.1)
        (algebraMap A (Localization.AtPrime p.1) s.1) ≠ 0 := by
      have : IsUnit (algebraMap A (Localization.AtPrime p.1) s.1) :=
        IsLocalization.map_units (Localization.AtPrime p.1) s
      exact (this.map (IsLocalRing.residue (Localization.AtPrime p.1))).ne_zero
    have hsB : IsLocalRing.residue (Localization.AtPrime q)
        (algebraMap B (Localization.AtPrime q) (e s.1)) ≠ 0 := by
      have heS : e s.1 ∈ q.primeCompl := hS ▸ ⟨s.1, s.2, rfl⟩
      have : IsUnit (algebraMap B (Localization.AtPrime q) (e s.1)) :=
        IsLocalization.map_units (Localization.AtPrime q) ⟨e s.1, heS⟩
      exact (this.map (IsLocalRing.residue (Localization.AtPrime q))).ne_zero
    have hres_a : ∀ r : A,
        eRes (IsLocalRing.residue (Localization.AtPrime p.1)
            (algebraMap A (Localization.AtPrime p.1) r)) =
          IsLocalRing.residue (Localization.AtPrime q)
            (algebraMap B (Localization.AtPrime q) (e r)) := fun r => by
      have hp_eq : IsLocalRing.residue (Localization.AtPrime p.1)
          (algebraMap A (Localization.AtPrime p.1) r) =
          algebraMap (A ⧸ p.1) p.1.ResidueField (Ideal.Quotient.mk p.1 r) := by
        rw [Ideal.algebraMap_quotient_residueField_mk p.1 r]
        rfl
      have hq_eq : IsLocalRing.residue (Localization.AtPrime q)
          (algebraMap B (Localization.AtPrime q) (e r)) =
          algebraMap (B ⧸ q) q.ResidueField (Ideal.Quotient.mk q (e r)) := by
        rw [Ideal.algebraMap_quotient_residueField_mk q (e r)]
        rfl
      rw [hp_eq, hq_eq, hcommRes]
      rfl
    apply mul_left_cancel₀ hsB
    calc IsLocalRing.residue (Localization.AtPrime q) (algebraMap B (Localization.AtPrime q) (e s.1)) *
          IsLocalRing.residue (Localization.AtPrime q)
            (eLoc (IsLocalization.mk' (Localization.AtPrime p.1) a s))
        = IsLocalRing.residue (Localization.AtPrime q)
            (eLoc (algebraMap A (Localization.AtPrime p.1) s.1 *
              IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by
          rw [map_mul, map_mul, IsLocalization.ringEquivOfRingEquiv_eq hS s.1]
      _ = IsLocalRing.residue (Localization.AtPrime q)
            (algebraMap B (Localization.AtPrime q) (e a)) := by
          rw [IsLocalization.mk'_spec', IsLocalization.ringEquivOfRingEquiv_eq hS a]
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p.1)
            (algebraMap A (Localization.AtPrime p.1) a)) := (hres_a a).symm
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p.1)
            (algebraMap A (Localization.AtPrime p.1) s.1 *
              IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by
          rw [IsLocalization.mk'_spec']
      _ = IsLocalRing.residue (Localization.AtPrime q) (algebraMap B (Localization.AtPrime q) (e s.1)) *
            eRes (IsLocalRing.residue (Localization.AtPrime p.1)
              (IsLocalization.mk' (Localization.AtPrime p.1) a s)) := by
          rw [map_mul, map_mul, hres_a s.1]
  change WithZero.log (Ring.ordFrac (B ⧸ q) (K := q.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime q) (eLoc u.val))) =
    WithZero.log (Ring.ordFrac (A ⧸ p.1) (K := p.1.ResidueField)
      (IsLocalRing.residue (Localization.AtPrime p.1) u.val))
  rw [hres_eq, show ∀ k, Ring.ordFrac _ (eRes k) = Ring.ordFrac _ k from
    TauCeti.Ring.ordFrac_map_of_ringEquiv eQuot eRes.toRingHom hcommRes]

/-- The canonical ring isomorphism `W.residueField y ≃+* (cycleComponent W y).functionField`
induced by the closed immersion `cycleComponentι W y`. -/
noncomputable def cycleComponentFunctionFieldEquiv {W : Scheme.{u}} (y : W) :
    W.residueField y ≃+* (cycleComponent W y).functionField := by
  let i := cycleComponentι W y
  let ξ := genericPoint (cycleComponent W y)
  have hgen : i ξ = y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have : IsIso (i.residueFieldMap ξ) :=
    AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks i ξ
  have hres_iso : IsIso ((cycleComponent W y).residue ξ) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨((cycleComponent W y).residue ξ).hom.injective,
      (cycleComponent W y).residue_surjective ξ⟩
  exact ((W.residueFieldCongr hgen).symm ≪≫ asIso (i.residueFieldMap ξ) ≪≫
    (asIso ((cycleComponent W y).residue ξ)).symm).commRingCatIsoToRingEquiv

/-- Evaluating `cycleComponentFunctionFieldEquiv y` on the residue of a germ `u ∈ Γ(W, O)` at
`y ∈ O` gives the germ of `(cycleComponentι W y).app O u` in `(cycleComponent W y).functionField`. -/
theorem cycleComponentFunctionFieldEquiv_residue_germ {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W]
    {O : W.Opens} {y : W} (hy : y ∈ O) (u : Γ(W, O)) :
    haveI : Nonempty ((cycleComponentι W y) ⁻¹ᵁ O : (cycleComponent W y).Opens) :=
      ⟨⟨genericPoint (cycleComponent W y), by
        have hgen : cycleComponentι W y (genericPoint (cycleComponent W y)) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        change cycleComponentι W y (genericPoint (cycleComponent W y)) ∈ O
        rwa [hgen]⟩⟩
    cycleComponentFunctionFieldEquiv y (W.residue y (W.presheaf.germ O y hy u)) =
      (cycleComponent W y).germToFunctionField ((cycleComponentι W y) ⁻¹ᵁ O)
        ((cycleComponentι W y).app O u) := by
  let i := cycleComponentι W y
  let Wy := cycleComponent W y
  let ξ := genericPoint Wy
  have hgen : i ξ = y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have hres_iso : IsIso (Wy.residue ξ) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(Wy.residue ξ).hom.injective, Wy.residue_surjective ξ⟩
  apply (Wy.residue ξ).hom.injective
  have hLHS : (Wy.residue ξ).hom
      (cycleComponentFunctionFieldEquiv y (W.residue y (W.presheaf.germ O y hy u))) =
      ((W.residueFieldCongr hgen).inv ≫ i.residueFieldMap ξ).hom
        (W.residue y (W.presheaf.germ O y hy u)) := by
    change ((asIso (Wy.residue ξ)).inv ≫ (asIso (Wy.residue ξ)).hom)
      (((W.residueFieldCongr hgen).inv ≫ i.residueFieldMap ξ).hom
        (W.residue y (W.presheaf.germ O y hy u))) = _
    rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [hLHS]
  have haux : ∀ {y' : W} (hy' : i ξ = y') (hO : y' ∈ O),
      ((W.residueFieldCongr hy').inv ≫ i.residueFieldMap ξ).hom
          (W.residue y' (W.presheaf.germ O y' hO u)) =
        (Wy.residue ξ).hom
          (Wy.presheaf.germ (i ⁻¹ᵁ O) ξ (show i ξ ∈ O from hy'.symm ▸ hO) (i.app O u)) := by
    rintro _ rfl hO
    simp only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp]
    rw [← ConcreteCategory.comp_apply, Scheme.residue_residueFieldMap, ConcreteCategory.comp_apply]
    congr 1
    exact i.germ_stalkMap_apply O ξ hO u
  exact haux hgen hy

/-- The tame symbol residue of `f, g : W.functionFieldˣ` at a codimension-one point `y` of a
normal locally Noetherian integral scheme `W`, viewed as a nonzero rational function on
`cycleComponent W y`. Built from `HodgeAtoms.kreschDivisorIntersectionResidue` applied to the
adic valuation of the DVR stalk `O_{W,y}` on `W.functionField`. -/
noncomputable def tameResidue (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
    [IsNormalScheme W] (y : W) (hy : Order.coheight y = 1) (f g : W.functionFieldˣ) :
    (cycleComponent W y).functionFieldˣ := by
  have hDVR : IsDiscreteValuationRing (W.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  let v := (IsDiscreteValuationRing.maximalIdeal (W.presheaf.stalk y)).valuation W.functionField
  let e := IsDiscreteValuationRing.equivValuationSubring (A := W.presheaf.stalk y) (K := W.functionField)
  let kred := HodgeAtoms.kreschDivisorIntersectionResidue v f g
  exact Units.map (cycleComponentFunctionFieldEquiv y).toMonoidHom
    (Units.map (IsLocalRing.ResidueField.mapEquiv e.symm).toMonoidHom kred)

/-- Characterization of `tameResidue` by any unit `v : (W.presheaf.stalk y)ˣ` mapping to
`g^{ord_y f} / f^{ord_y g}` in `W.functionField`. -/
theorem tameResidue_eq_of_eq (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
    [IsNormalScheme W] (y : W) (hy : Order.coheight y = 1) (f g : W.functionFieldˣ)
    (v : (W.presheaf.stalk y)ˣ)
    (hv :
      haveI : IsDiscreteValuationRing (W.presheaf.stalk y) :=
        IsNormalScheme.isDiscreteValuationRing_stalk y hy
      algebraMap (W.presheaf.stalk y) W.functionField v.val =
        (g : W.functionField) ^
          WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (f : W.functionField)) /
        (f : W.functionField) ^
          WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (g : W.functionField))) :
    tameResidue W y hy f g =
      Units.map
        ((cycleComponentFunctionFieldEquiv y).toMonoidHom.comp (W.residue y).hom.toMonoidHom) v := by
  have hDVR : IsDiscreteValuationRing (W.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  have hord : ∀ x : W.functionField,
      WithZero.log (Ring.ordFrac (W.presheaf.stalk y) x) =
        Valuation.ord ((IsDiscreteValuationRing.maximalIdeal (W.presheaf.stalk y)).valuation W.functionField) x := by
    intro x
    rw [Ring.ordFrac_eq_valuation_inv, Valuation.ord_def, WithZero.log_inv]
  rw [hord (f : W.functionField), hord (g : W.functionField)] at hv
  have he_val : ∀ x : W.presheaf.stalk y,
      ((IsDiscreteValuationRing.equivValuationSubring (A := W.presheaf.stalk y) (K := W.functionField) x :
        ((IsDiscreteValuationRing.maximalIdeal (W.presheaf.stalk y)).valuation W.functionField).valuationSubring) :
        W.functionField)
          = algebraMap (W.presheaf.stalk y) W.functionField x := fun x => rfl
  let val := (IsDiscreteValuationRing.maximalIdeal (W.presheaf.stalk y)).valuation W.functionField
  let e := IsDiscreteValuationRing.equivValuationSubring (A := W.presheaf.stalk y) (K := W.functionField)
  let kred := HodgeAtoms.kreschDivisorIntersectionResidue val f g
  have hinner : Units.map (IsLocalRing.ResidueField.mapEquiv e.symm).toMonoidHom kred =
      Units.map (W.residue y).hom.toMonoidHom v := by
    apply Units.ext
    have hmem : (g ^ val.ord (f : W.functionField) / f ^ val.ord (g : W.functionField)) ∈ val.valuationSubring.unitGroup := by
      apply (val.mem_unitGroup_iff_ord_eq_zero _).2
      simp only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
      rw [val.ord_div (zpow_ne_zero _ g.ne_zero) (zpow_ne_zero _ f.ne_zero), val.ord_zpow, val.ord_zpow]
      ring
    have hsub : val.valuationSubring.unitGroupMulEquiv
        (⟨g ^ val.ord (f : W.functionField) / f ^ val.ord (g : W.functionField), hmem⟩ : val.valuationSubring.unitGroup) = e v.val := by
      apply Subtype.ext
      show ((val.valuationSubring.unitGroupMulEquiv (⟨g ^ val.ord (f : W.functionField) / f ^ val.ord (g : W.functionField), hmem⟩ : val.valuationSubring.unitGroup) : val.valuationSubring) : W.functionField) = ((e v.val : val.valuationSubring) : W.functionField)
      rw [he_val, hv, ValuationSubring.coe_unitGroupMulEquiv_apply]
      simp only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
      rfl
    have hres : (IsLocalRing.ResidueField.mapEquiv e.symm kred : IsLocalRing.ResidueField (W.presheaf.stalk y)) =
        IsLocalRing.residue (W.presheaf.stalk y) v.val := by
      have hkred : (kred : IsLocalRing.ResidueField val.valuationSubring) =
          IsLocalRing.residue val.valuationSubring
            (val.valuationSubring.unitGroupMulEquiv (⟨g ^ val.ord (f : W.functionField) / f ^ val.ord (g : W.functionField), hmem⟩ : val.valuationSubring.unitGroup)) := rfl
      rw [hkred]
      show (IsLocalRing.ResidueField.map (e.symm : val.valuationSubring →+* (W.presheaf.stalk y)))
        (IsLocalRing.residue val.valuationSubring (val.valuationSubring.unitGroupMulEquiv (⟨g ^ val.ord (f : W.functionField) / f ^ val.ord (g : W.functionField), hmem⟩ : val.valuationSubring.unitGroup))) = _
      rw [IsLocalRing.ResidueField.map_residue]
      rw [hsub]
      exact congrArg (IsLocalRing.residue (W.presheaf.stalk y)) (RingEquiv.symm_apply_apply e v.val)
    exact hres
  unfold tameResidue
  dsimp only
  have hcomp : Units.map ((cycleComponentFunctionFieldEquiv y).toMonoidHom.comp (W.residue y).hom.toMonoidHom) v =
      Units.map (cycleComponentFunctionFieldEquiv y).toMonoidHom (Units.map (W.residue y).hom.toMonoidHom v) := rfl
  rw [hcomp, hinner]

/-- **Bridge lemma (single codimension-one component):** for a codimension-one point `y ⤳ z`
passing through a codimension-two point `z` of a normal integral scheme `W` locally of finite type
over a field `K`, the coefficient at `z` of `(cycleComponentι W y)_* div(tameResidue W y f g)`
equals `tameSymbolTerm (W.presheaf.stalk z) p_y hp_y f_z g_z`. -/
theorem tameSymbolTerm_eq_ord_cycleComponent (K : Type u) [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [LocallyOfFiniteType (W ↘ Spec (.of K))]
    [AlgebraicGeometry.IsIntegral W] [IsNormalScheme W]
    {y z : W} (hy : Order.coheight y = 1) (hz : Order.coheight z = 2) (hyz : y ⤳ z)
    (f g : W.functionFieldˣ) :
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of K))
    haveI : IsNoetherianRing (W.presheaf.stalk z) := inferInstance
    haveI : IsIntegrallyClosed (W.presheaf.stalk z) := inferInstance
    haveI : Ring.KrullDimLE 2 (W.presheaf.stalk z) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
    haveI : IsLocallyNoetherian (cycleComponent W y) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y)
    let p : Ideal (W.presheaf.stalk z) :=
      (IsLocalRing.maximalIdeal (W.presheaf.stalk y)).comap (W.presheaf.stalkSpecializes hyz).hom
    have hp_ht : p.height = 1 := by
      have : p.IsPrime := inferInstance
      let : Algebra (W.presheaf.stalk z) (W.presheaf.stalk y) :=
        (W.presheaf.stalkSpecializes hyz).hom.toAlgebra
      have hloc := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hyz
      have heq : ringKrullDim (W.presheaf.stalk y) = ringKrullDim (Localization.AtPrime p) :=
        ringKrullDim_eq_of_ringEquiv
          (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y) (Localization.AtPrime p)).toRingEquiv
      have h1 := ringKrullDim_stalk_eq_coheight (X := W) y
      rw [hy, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
      exact_mod_cast h1
    let eFracZ : W.functionField ≃+* FractionRing (W.presheaf.stalk z) :=
      (IsLocalization.algEquiv (nonZeroDivisors (W.presheaf.stalk z))
        W.functionField (FractionRing (W.presheaf.stalk z))).toRingEquiv
    AlgebraicCycle.map (cycleComponentι W y) height height
        (AlgebraicCycle.div (tameResidue W y hy f g)) z =
      tameSymbolTerm (W.presheaf.stalk z) p hp_ht
        (Units.map eFracZ.toMonoidHom f) (Units.map eFracZ.toMonoidHom g) := by
  dsimp only
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of K))
  have : Ring.KrullDimLE 2 (W.presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
  have : IsLocallyNoetherian (cycleComponent W y) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y)
  have : IsDiscreteValuationRing (W.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  let i := cycleComponentι W y
  let Wy := cycleComponent W y
  let : Wy.Over (Spec (.of K)) := ⟨i ≫ W ↘ Spec (.of K)⟩
  have : i.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Wy ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ W ↘ Spec (.of K)))
  let A := W.presheaf.stalk z
  let p : Ideal A :=
    (IsLocalRing.maximalIdeal (W.presheaf.stalk y)).comap (W.presheaf.stalkSpecializes hyz).hom
  let : Algebra A (W.presheaf.stalk y) := (W.presheaf.stalkSpecializes hyz).hom.toAlgebra
  have hloc_y : IsLocalization.AtPrime (W.presheaf.stalk y) p :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hyz
  let eLoc : W.presheaf.stalk y ≃+* Localization.AtPrime p :=
    (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y) (Localization.AtPrime p)).toRingEquiv
  have hp_ht : p.height = 1 := by
    have heq : ringKrullDim (W.presheaf.stalk y) = ringKrullDim (Localization.AtPrime p) :=
      ringKrullDim_eq_of_ringEquiv eLoc
    have h1 := ringKrullDim_stalk_eq_coheight (X := W) y
    rw [hy, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
    exact_mod_cast h1
  let eFracZ : W.functionField ≃+* FractionRing A :=
    (IsLocalization.algEquiv (nonZeroDivisors A) W.functionField (FractionRing A)).toRingEquiv
  -- Unique preimage `z₀ : Wy` of `z` under `i = cycleComponentι W y`.
  let ξ := genericPoint Wy
  have hgen : i ξ = y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have hz_mem : z ∈ Set.range i := by
    have hsub : closure {y} ⊆ Set.range i :=
      i.isClosedMap.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨ξ, hgen⟩)
    exact hsub (specializes_iff_mem_closure.mp hyz)
  obtain ⟨z₀, hz₀⟩ := hz_mem
  have hmap_z : AlgebraicCycle.map i height height
      (AlgebraicCycle.div (tameResidue W y hy f g)) z =
      Wy.ord (tameResidue W y hy f g : Wy.functionField) z₀ := by
    rw [AlgebraicCycle.map_height_apply K]
    have hpre : i ⁻¹' {z} = {z₀} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hw => i.isClosedEmbedding.injective (hw.trans hz₀.symm), fun hw => hw ▸ hz₀⟩
    rw [hpre, finsum_mem_singleton, AlgebraicCycle.div_apply,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, Nat.cast_one, mul_one]
  rw [hmap_z]
  -- Show `ker (i.stalkMap z₀) = p` using the specialization square to the generic point `ξ` of `Wy`.
  have hξz₀ : ξ ⤳ z₀ := genericPoint_specializes z₀
  let φz : A →+* Wy.presheaf.stalk z₀ :=
    ((W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).hom ≫ i.stalkMap z₀).hom
  have hφz_surj : Function.Surjective φz := by
    have h1 : Function.Surjective (i.stalkMap z₀).hom :=
      SurjectiveOnStalks.stalkMap_surjective i z₀
    have h2 : Function.Surjective (W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).hom.hom :=
      (W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).commRingCatIsoToRingEquiv.surjective
    exact h1.comp h2
  have hsq_hom :
      (W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).hom ≫ i.stalkMap z₀ ≫
          Wy.presheaf.stalkSpecializes hξz₀ =
        W.presheaf.stalkSpecializes hyz ≫
          (W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ := by
    have haux : ∀ {z' y' : W} (hz' : i z₀ = z') (hy' : i ξ = y') (h : y' ⤳ z'),
        (W.presheaf.stalkCongr (Inseparable.of_eq hz'.symm)).hom ≫ i.stalkMap z₀ ≫
            Wy.presheaf.stalkSpecializes hξz₀ =
          W.presheaf.stalkSpecializes h ≫
            (W.presheaf.stalkCongr (Inseparable.of_eq hy'.symm)).hom ≫ i.stalkMap ξ := by
      rintro _ _ rfl rfl h
      simpa using (Scheme.Hom.stalkSpecializes_stalkMap i ξ z₀ hξz₀).symm
    exact haux hz₀ hgen hyz
  have hsq : ∀ a : A,
      (Wy.presheaf.stalkSpecializes hξz₀).hom (φz a) =
        ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ).hom
          ((W.presheaf.stalkSpecializes hyz).hom a) := fun a =>
    congrArg (fun f => f.hom a) hsq_hom
  have hker_ξ : RingHom.ker
      (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ).hom) =
      IsLocalRing.maximalIdeal (W.presheaf.stalk y) := by
    have hsurj_ξ : Function.Surjective
        (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ).hom) :=
      (SurjectiveOnStalks.stalkMap_surjective i ξ).comp
        (W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).commRingCatIsoToRingEquiv.surjective
    exact IsLocalRing.ker_eq_maximalIdeal _ hsurj_ξ
  have hφz_ker : RingHom.ker φz = p := by
    ext a
    rw [RingHom.mem_ker]
    have hinj := TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_injective (X := Wy) hξz₀
    rw [← hinj.eq_iff, map_zero, hsq a]
    change (W.presheaf.stalkSpecializes hyz).hom a ∈
      RingHom.ker (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ).hom) ↔ _
    rw [hker_ξ]
    rfl
  let eQuot : (A ⧸ p) ≃+* Wy.presheaf.stalk z₀ :=
    (Ideal.quotEquivOfEq hφz_ker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hφz_surj)
  -- `z₀` has codimension 1 in `Wy`, because `Wy.presheaf.stalk z₀ ≃ A ⧸ p` has Krull dim 1.
  have hz₀_coh : Order.coheight z₀ = 1 := by
    have hdim_z₀ := ringKrullDim_stalk_eq_coheight (X := Wy) z₀
    have hAp_le1 : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp_ht
    have hneq : y ≠ z := by
      rintro rfl
      rw [hy] at hz
      exact absurd hz (by decide)
    have hp_lt : p < IsLocalRing.maximalIdeal A :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
        (mt (TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff hyz).mp hneq)
    have hAp_ge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
      have hmax_ne_bot : (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk p) ≠ ⊥ := by
        intro hbot
        obtain ⟨x, hxM, hxp⟩ : ∃ x ∈ IsLocalRing.maximalIdeal A, x ∉ p := by
          by_contra! hall; exact hp_lt.not_ge hall
        have hx0 : Ideal.Quotient.mk p x = 0 := by
          have : Ideal.Quotient.mk p x ∈ (⊥ : Ideal (A ⧸ p)) :=
            hbot ▸ Ideal.mem_map_of_mem _ hxM
          exact Ideal.mem_bot.mp this
        exact hxp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
      have hmax_prime : ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk p)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hp_lt.le)
      have hht1 : (1 : ℕ∞) ≤ ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk p)).height := by
        calc (1 : ℕ∞) = 0 + 1 := by norm_num
          _ ≤ (⊥ : Ideal (A ⧸ p)).height + 1 := by gcongr; exact bot_le
          _ ≤ _ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hmax_ne_bot)
      exact (WithBot.coe_le_coe.mpr hht1).trans Ideal.height_le_ringKrullDim_of_isPrime
    have hAp_eq1 : ringKrullDim (A ⧸ p) = 1 :=
      le_antisymm (Ring.krullDimLE_iff.mp hAp_le1) hAp_ge1
    rw [ringKrullDim_eq_of_ringEquiv eQuot.symm, hAp_eq1] at hdim_z₀
    exact_mod_cast hdim_z₀.symm
  have : Ring.KrullDimLE 1 (Wy.presheaf.stalk z₀) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz₀_coh]; rfl
  rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac z₀ hz₀_coh _
    (tameResidue W y hy f g).ne_zero]
  -- Match the unit `v` witnessing `tameResidue` with the unit `u` witnessing `tameSymbolTerm`.
  have : IsNoetherianRing (A ⧸ p) :=
    isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp_ht
  let : Algebra (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
      p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
      (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp_ht _
  have hcommLoc : ∀ x : W.presheaf.stalk y,
      eFracZ (algebraMap (W.presheaf.stalk y) W.functionField x) =
        algebraMap (Localization.AtPrime p) (FractionRing A) (eLoc x) := by
    intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    dsimp only
    have hs0 : algebraMap A (FractionRing A) s.1 ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s.2)
        (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))
    apply mul_left_cancel₀ hs0
    have heFracA : ∀ r : A, eFracZ (algebraMap A W.functionField r) = algebraMap A (FractionRing A) r :=
      fun r => AlgEquiv.commutes
        (IsLocalization.algEquiv (nonZeroDivisors A) W.functionField (FractionRing A)) r
    have hsp : ∀ r : A, algebraMap (W.presheaf.stalk y) W.functionField
        (algebraMap A (W.presheaf.stalk y) r) = algebraMap A W.functionField r := fun r =>
      TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes hyz r
    have heLoc_r : ∀ r : A, eLoc (algebraMap A (W.presheaf.stalk y) r) =
        algebraMap A (Localization.AtPrime p) r := fun r => AlgEquiv.commutes _ r
    calc algebraMap A (FractionRing A) s.1 *
          eFracZ (algebraMap (W.presheaf.stalk y) W.functionField
            (IsLocalization.mk' (W.presheaf.stalk y) a s))
        = eFracZ (algebraMap A W.functionField s.1) *
          eFracZ (algebraMap (W.presheaf.stalk y) W.functionField
            (IsLocalization.mk' (W.presheaf.stalk y) a s)) := by rw [heFracA s.1]
      _ = eFracZ (algebraMap (W.presheaf.stalk y) W.functionField
            (algebraMap A (W.presheaf.stalk y) s.1 *
              IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [← hsp s.1, ← map_mul, ← map_mul]
      _ = eFracZ (algebraMap A W.functionField a) := by
          rw [IsLocalization.mk'_spec', hsp a]
      _ = algebraMap A (FractionRing A) a := heFracA a
      _ = algebraMap (Localization.AtPrime p) (FractionRing A)
            (eLoc (algebraMap A (W.presheaf.stalk y) s.1 *
              IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [IsLocalization.mk'_spec', heLoc_r a,
            ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p)]
      _ = algebraMap A (FractionRing A) s.1 *
            algebraMap (Localization.AtPrime p) (FractionRing A)
              (eLoc (IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [map_mul, map_mul, heLoc_r s.1,
            ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p)]
  obtain ⟨u, hu, -⟩ := existsUnique_unit_tameRatio A p hp_ht
    (Units.map eFracZ.toMonoidHom f) (Units.map eFracZ.toMonoidHom g)
  let v : (W.presheaf.stalk y)ˣ := Units.map eLoc.symm.toMonoidHom u
  have hord_f : Ring.ordFrac (Localization.AtPrime p) (eFracZ (f : W.functionField)) =
      Ring.ordFrac (W.presheaf.stalk y) (f : W.functionField) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eLoc eFracZ.toRingHom hcommLoc (f : W.functionField)
  have hord_g : Ring.ordFrac (Localization.AtPrime p) (eFracZ (g : W.functionField)) =
      Ring.ordFrac (W.presheaf.stalk y) (g : W.functionField) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eLoc eFracZ.toRingHom hcommLoc (g : W.functionField)
  have hv : algebraMap (W.presheaf.stalk y) W.functionField v.val =
      (g : W.functionField) ^
        WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (f : W.functionField)) /
      (f : W.functionField) ^
        WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (g : W.functionField)) := by
    apply eFracZ.injective
    rw [hcommLoc v.val]
    have hev : eLoc v.val = u.val := eLoc.apply_symm_apply u.val
    rw [hev, hu]
    change (eFracZ (g : W.functionField)) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (eFracZ (f : W.functionField))) /
      (eFracZ (f : W.functionField)) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (eFracZ (g : W.functionField))) = _
    rw [hord_f, hord_g, map_div₀, map_zpow₀, map_zpow₀]
  rw [tameResidue_eq_of_eq W y hy f g v hv,
    tameSymbolTerm_eq_of_eq A p hp_ht _ _ u hu]
  -- Compare `Ring.ordFrac (Wy.presheaf.stalk z₀)` with `Ring.ordFrac (A ⧸ p)` via `eQuot` and `eRes`.
  have hNZD_p : (nonZeroDivisors (A ⧸ p)).map eQuot.toMonoidHom =
      nonZeroDivisors (Wy.presheaf.stalk z₀) := by
    ext x
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun h => ha (eQuot.injective (h.trans (map_zero eQuot).symm))
    · intro hx
      exact ⟨eQuot.symm x, fun h => hx (by simpa using congrArg eQuot h), eQuot.apply_symm_apply x⟩
  let eRes : p.ResidueField ≃+* Wy.functionField :=
    IsLocalization.ringEquivOfRingEquiv p.ResidueField Wy.functionField eQuot hNZD_p
  have hcommRes : ∀ x : A ⧸ p,
      eRes (algebraMap (A ⧸ p) p.ResidueField x) =
        algebraMap (Wy.presheaf.stalk z₀) Wy.functionField (eQuot x) := fun x =>
    IsLocalization.ringEquivOfRingEquiv_eq hNZD_p x
  -- Show `eRes (IsLocalRing.residue _ u.val) = cycleComponentFunctionFieldEquiv y (W.residue y v.val)`.
  have hres_match :
      (Units.map ((cycleComponentFunctionFieldEquiv y).toMonoidHom.comp (W.residue y).hom.toMonoidHom) v :
        Wy.functionField) =
      eRes (IsLocalRing.residue (Localization.AtPrime p) u.val) := by
    change cycleComponentFunctionFieldEquiv y (W.residue y v.val) =
      eRes (IsLocalRing.residue (Localization.AtPrime p) u.val)
    obtain ⟨⟨a, s⟩, hv_mk⟩ := IsLocalization.mk'_surjective p.primeCompl v.val
    dsimp only at hv_mk
    have hu_mk : u.val = IsLocalization.mk' (Localization.AtPrime p) a s := by
      have : eLoc v.val = u.val := eLoc.apply_symm_apply u.val
      rw [← this, ← hv_mk]
      have hmul : algebraMap A (Localization.AtPrime p) s.1 *
          eLoc (IsLocalization.mk' (W.presheaf.stalk y) a s) =
          algebraMap A (Localization.AtPrime p) a := by
        have hs_eq : eLoc (algebraMap A (W.presheaf.stalk y) s.1) =
            algebraMap A (Localization.AtPrime p) s.1 :=
          AlgEquiv.commutes (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y)
            (Localization.AtPrime p)) s.1
        have ha_eq : eLoc (algebraMap A (W.presheaf.stalk y) a) =
            algebraMap A (Localization.AtPrime p) a :=
          AlgEquiv.commutes (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y)
            (Localization.AtPrime p)) a
        rw [← hs_eq, ← map_mul, IsLocalization.mk'_spec', ha_eq]
      have hunit : IsUnit (algebraMap A (Localization.AtPrime p) s.1) :=
        IsLocalization.map_units (Localization.AtPrime p) s
      apply hunit.mul_left_cancel
      rw [hmul, IsLocalization.mk'_spec']
    rw [← hv_mk, hu_mk]
    -- Both sides send `a / s` to `(φz a) / (φz s)` inside `Wy.functionField`!
    have hmap_a : ∀ r : A,
        cycleComponentFunctionFieldEquiv y (W.residue y (algebraMap A (W.presheaf.stalk y) r)) =
          eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) r)) := by
      intro r
      have hr_rhs : eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) r)) =
          algebraMap (Wy.presheaf.stalk z₀) Wy.functionField (φz r) := by
        have h1 : IsLocalRing.residue (Localization.AtPrime p)
              (algebraMap A (Localization.AtPrime p) r) =
            algebraMap (A ⧸ p) p.ResidueField (Ideal.Quotient.mk p r) := by
          rw [Ideal.algebraMap_quotient_residueField_mk p r]; rfl
        rw [h1, hcommRes]
        rfl
      rw [hr_rhs]
      -- Now match LHS with `algebraMap (Wy.presheaf.stalk z₀) Wy.functionField (φz r) = stalkSpecializes hξz₀ (φz r)`.
      have hr_lhs : cycleComponentFunctionFieldEquiv y
            (W.residue y (algebraMap A (W.presheaf.stalk y) r)) =
          ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ).hom
            ((W.presheaf.stalkSpecializes hyz).hom r) := by
        have hres_iso : IsIso ((cycleComponent W y).residue ξ) := by
          rw [ConcreteCategory.isIso_iff_bijective]
          exact ⟨((cycleComponent W y).residue ξ).hom.injective,
            (cycleComponent W y).residue_surjective ξ⟩
        apply ((cycleComponent W y).residue ξ).hom.injective
        -- Evaluate `(cycleComponent W y).residue ξ` on both sides.
        change (cycleComponent W y).residue ξ
            (((W.residueFieldCongr hgen).symm ≪≫ asIso (i.residueFieldMap ξ) ≪≫
              (asIso ((cycleComponent W y).residue ξ)).symm).hom
              (W.residue y ((W.presheaf.stalkSpecializes hyz).hom r))) =
          (cycleComponent W y).residue ξ
            (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ).hom
              ((W.presheaf.stalkSpecializes hyz).hom r))
        simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply]
        have hcancel : ∀ x, ((cycleComponent W y).residue ξ).hom
            ((asIso ((cycleComponent W y).residue ξ)).inv.hom x) = x := fun x => by
          change ((asIso ((cycleComponent W y).residue ξ)).inv ≫
            (cycleComponent W y).residue ξ) x = x
          simp
        rw [hcancel]
        have hξ_nat : W.residue y ≫ (W.residueFieldCongr hgen).inv ≫ i.residueFieldMap ξ =
            (W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ i.stalkMap ξ ≫
              Wy.residue ξ := by
          have haux : ∀ {y' : W} (hy' : i ξ = y'),
              W.residue y' ≫ (W.residueFieldCongr hy').inv ≫ i.residueFieldMap ξ =
                (W.presheaf.stalkCongr (Inseparable.of_eq hy'.symm)).hom ≫ i.stalkMap ξ ≫
                  Wy.residue ξ := by
            rintro _ rfl
            simpa using Scheme.residue_residueFieldMap i ξ
          exact haux hgen
        exact congrArg (fun f => f.hom ((W.presheaf.stalkSpecializes hyz).hom r)) hξ_nat
      rw [hr_lhs, ← hsq r]
      rfl
    have hs_ne : eRes (IsLocalRing.residue (Localization.AtPrime p)
        (algebraMap A (Localization.AtPrime p) s.1)) ≠ 0 := by
      have : IsUnit (algebraMap A (Localization.AtPrime p) s.1) :=
        IsLocalization.map_units (Localization.AtPrime p) s
      exact (this.map (eRes.toRingHom.comp (IsLocalRing.residue (Localization.AtPrime p)))).ne_zero
    apply mul_left_cancel₀ hs_ne
    calc eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) s.1)) *
          cycleComponentFunctionFieldEquiv y
            (W.residue y (IsLocalization.mk' (W.presheaf.stalk y) a s))
        = cycleComponentFunctionFieldEquiv y
            (W.residue y (algebraMap A (W.presheaf.stalk y) s.1 *
              IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [← hmap_a s.1, ← map_mul, ← map_mul]
      _ = cycleComponentFunctionFieldEquiv y (W.residue y (algebraMap A (W.presheaf.stalk y) a)) := by
          rw [IsLocalization.mk'_spec']
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) a)) := hmap_a a
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) s.1 *
              IsLocalization.mk' (Localization.AtPrime p) a s)) := by
          rw [IsLocalization.mk'_spec']
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) s.1)) *
          eRes (IsLocalRing.residue (Localization.AtPrime p)
            (IsLocalization.mk' (Localization.AtPrime p) a s)) := by
          rw [map_mul, map_mul]
  rw [hres_match, show ∀ k, Ring.ordFrac _ (eRes k) = Ring.ordFrac _ k from
    TauCeti.Ring.ordFrac_map_of_ringEquiv eQuot eRes.toRingHom hcommRes]

/-- Generalization of `tameSymbolTerm_eq_ord_cycleComponent` to any integral closed subscheme
`j : T ⟶ W` with generic point mapping to `y` and rational function `r_T` whose residue at the
generic point matches `W.residue y v`. -/
private theorem ord_closedImmersion_eq_tameSymbolTerm (K : Type u) [Field K] {W T : Scheme.{u}}
    [W.Over (Spec (.of K))] [LocallyOfFiniteType (W ↘ Spec (.of K))]
    [AlgebraicGeometry.IsIntegral W] [IsNormalScheme W] [AlgebraicGeometry.IsIntegral T]
    (j : T ⟶ W) [IsClosedImmersion j]
    {y z : W} (hy : Order.coheight y = 1) (hz : Order.coheight z = 2) (hyz : y ⤳ z)
    (hgen : j (genericPoint T) = y)
    (f g : W.functionFieldˣ) (rT : T.functionFieldˣ)
    (hrT : ∀ (v : (W.presheaf.stalk y)ˣ),
      (haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of K))
       haveI : IsDiscreteValuationRing (W.presheaf.stalk y) :=
         IsNormalScheme.isDiscreteValuationRing_stalk y hy
       algebraMap (W.presheaf.stalk y) W.functionField v.val =
         (g : W.functionField) ^
           WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (f : W.functionField)) /
         (f : W.functionField) ^
           WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (g : W.functionField))) →
      (T.residue (genericPoint T)).hom (rT : T.functionField) =
        (j.residueFieldMap (genericPoint T)).hom
          ((W.residueFieldCongr hgen).inv.hom ((W.residue y).hom v.val))) :
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of K))
    haveI : IsNoetherianRing (W.presheaf.stalk z) := inferInstance
    haveI : IsIntegrallyClosed (W.presheaf.stalk z) := inferInstance
    haveI : Ring.KrullDimLE 2 (W.presheaf.stalk z) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
    haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian j
    let p : Ideal (W.presheaf.stalk z) :=
      (IsLocalRing.maximalIdeal (W.presheaf.stalk y)).comap (W.presheaf.stalkSpecializes hyz).hom
    have hp_ht : p.height = 1 := by
      have : p.IsPrime := inferInstance
      let : Algebra (W.presheaf.stalk z) (W.presheaf.stalk y) :=
        (W.presheaf.stalkSpecializes hyz).hom.toAlgebra
      have hloc := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hyz
      have heq : ringKrullDim (W.presheaf.stalk y) = ringKrullDim (Localization.AtPrime p) :=
        ringKrullDim_eq_of_ringEquiv
          (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y) (Localization.AtPrime p)).toRingEquiv
      have h1 := ringKrullDim_stalk_eq_coheight (X := W) y
      rw [hy, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
      exact_mod_cast h1
    let eFracZ : W.functionField ≃+* FractionRing (W.presheaf.stalk z) :=
      (IsLocalization.algEquiv (nonZeroDivisors (W.presheaf.stalk z))
        W.functionField (FractionRing (W.presheaf.stalk z))).toRingEquiv
    AlgebraicCycle.map j height height (AlgebraicCycle.div rT) z =
      tameSymbolTerm (W.presheaf.stalk z) p hp_ht
        (Units.map eFracZ.toMonoidHom f) (Units.map eFracZ.toMonoidHom g) := by
  dsimp only
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of K))
  have : Ring.KrullDimLE 2 (W.presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian j
  have : IsDiscreteValuationRing (W.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  let : T.Over (Spec (.of K)) := ⟨j ≫ W ↘ Spec (.of K)⟩
  have : j.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (T ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ W ↘ Spec (.of K)))
  let A := W.presheaf.stalk z
  let p : Ideal A :=
    (IsLocalRing.maximalIdeal (W.presheaf.stalk y)).comap (W.presheaf.stalkSpecializes hyz).hom
  let : Algebra A (W.presheaf.stalk y) := (W.presheaf.stalkSpecializes hyz).hom.toAlgebra
  have hloc_y : IsLocalization.AtPrime (W.presheaf.stalk y) p :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hyz
  let eLoc : W.presheaf.stalk y ≃+* Localization.AtPrime p :=
    (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y) (Localization.AtPrime p)).toRingEquiv
  have hp_ht : p.height = 1 := by
    have heq : ringKrullDim (W.presheaf.stalk y) = ringKrullDim (Localization.AtPrime p) :=
      ringKrullDim_eq_of_ringEquiv eLoc
    have h1 := ringKrullDim_stalk_eq_coheight (X := W) y
    rw [hy, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
    exact_mod_cast h1
  let eFracZ : W.functionField ≃+* FractionRing A :=
    (IsLocalization.algEquiv (nonZeroDivisors A) W.functionField (FractionRing A)).toRingEquiv
  let ξ := genericPoint T
  have hz_mem : z ∈ Set.range j := by
    have hsub : closure {y} ⊆ Set.range j :=
      j.isClosedMap.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨ξ, hgen⟩)
    exact hsub (specializes_iff_mem_closure.mp hyz)
  obtain ⟨z₀, hz₀⟩ := hz_mem
  have hmap_z : AlgebraicCycle.map j height height (AlgebraicCycle.div rT) z =
      T.ord (rT : T.functionField) z₀ := by
    rw [AlgebraicCycle.map_height_apply K]
    have hpre : j ⁻¹' {z} = {z₀} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hw => j.isClosedEmbedding.injective (hw.trans hz₀.symm), fun hw => hw ▸ hz₀⟩
    rw [hpre, finsum_mem_singleton, AlgebraicCycle.div_apply,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, Nat.cast_one, mul_one]
  rw [hmap_z]
  have hξz₀ : ξ ⤳ z₀ := genericPoint_specializes z₀
  let φz : A →+* T.presheaf.stalk z₀ :=
    ((W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).hom ≫ j.stalkMap z₀).hom
  have hφz_surj : Function.Surjective φz :=
    (SurjectiveOnStalks.stalkMap_surjective j z₀).comp
      (W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).commRingCatIsoToRingEquiv.surjective
  have hsq_hom :
      (W.presheaf.stalkCongr (Inseparable.of_eq hz₀.symm)).hom ≫ j.stalkMap z₀ ≫
          T.presheaf.stalkSpecializes hξz₀ =
        W.presheaf.stalkSpecializes hyz ≫
          (W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ := by
    have haux : ∀ {z' y' : W} (hz' : j z₀ = z') (hy' : j ξ = y') (h : y' ⤳ z'),
        (W.presheaf.stalkCongr (Inseparable.of_eq hz'.symm)).hom ≫ j.stalkMap z₀ ≫
            T.presheaf.stalkSpecializes hξz₀ =
          W.presheaf.stalkSpecializes h ≫
            (W.presheaf.stalkCongr (Inseparable.of_eq hy'.symm)).hom ≫ j.stalkMap ξ := by
      rintro _ _ rfl rfl h
      simpa using (Scheme.Hom.stalkSpecializes_stalkMap j ξ z₀ hξz₀).symm
    exact haux hz₀ hgen hyz
  have hsq : ∀ a : A,
      (T.presheaf.stalkSpecializes hξz₀).hom (φz a) =
        ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom
          ((W.presheaf.stalkSpecializes hyz).hom a) := fun a =>
    congrArg (fun f => f.hom a) hsq_hom
  have hker_ξ : RingHom.ker
      (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom) =
      IsLocalRing.maximalIdeal (W.presheaf.stalk y) :=
    IsLocalRing.ker_eq_maximalIdeal _
      ((SurjectiveOnStalks.stalkMap_surjective j ξ).comp
        (W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).commRingCatIsoToRingEquiv.surjective)
  have hφz_ker : RingHom.ker φz = p := by
    ext a
    rw [RingHom.mem_ker]
    have hinj := TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_injective (X := T) hξz₀
    rw [← hinj.eq_iff, map_zero, hsq a]
    change (W.presheaf.stalkSpecializes hyz).hom a ∈
      RingHom.ker (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom) ↔ _
    rw [hker_ξ]
    rfl
  let eQuot : (A ⧸ p) ≃+* T.presheaf.stalk z₀ :=
    (Ideal.quotEquivOfEq hφz_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφz_surj)
  have hz₀_coh : Order.coheight z₀ = 1 := by
    have hdim_z₀ := ringKrullDim_stalk_eq_coheight (X := T) z₀
    have hAp_le1 : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp_ht
    have hneq : y ≠ z := by rintro rfl; rw [hy] at hz; exact absurd hz (by decide)
    have hp_lt : p < IsLocalRing.maximalIdeal A :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
        (mt (TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff hyz).mp hneq)
    have hAp_ge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
      have hmax_ne_bot : (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk p) ≠ ⊥ := by
        intro hbot
        obtain ⟨x, hxM, hxp⟩ : ∃ x ∈ IsLocalRing.maximalIdeal A, x ∉ p := by
          by_contra! hall; exact hp_lt.not_ge hall
        have hx0 : Ideal.Quotient.mk p x = 0 :=
          Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hxM)
        exact hxp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
      have hmax_prime : ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk p)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hp_lt.le)
      have hht1 : (1 : ℕ∞) ≤ ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk p)).height := by
        calc (1 : ℕ∞) = 0 + 1 := by norm_num
          _ ≤ (⊥ : Ideal (A ⧸ p)).height + 1 := by gcongr; exact bot_le
          _ ≤ _ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hmax_ne_bot)
      exact (WithBot.coe_le_coe.mpr hht1).trans Ideal.height_le_ringKrullDim_of_isPrime
    rw [ringKrullDim_eq_of_ringEquiv eQuot.symm,
      le_antisymm (Ring.krullDimLE_iff.mp hAp_le1) hAp_ge1] at hdim_z₀
    exact_mod_cast hdim_z₀.symm
  have : Ring.KrullDimLE 1 (T.presheaf.stalk z₀) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz₀_coh]; rfl
  rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac z₀ hz₀_coh _ rT.ne_zero]
  have : IsNoetherianRing (A ⧸ p) :=
    isNoetherianRing_of_surjective A (A ⧸ p) (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 (A ⧸ p) := krullDimLE_one_quotient_of_height_eq_one A p hp_ht
  let : Algebra (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) (FractionRing A)
      p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p)
      (FractionRing A) p.primeCompl (nonZeroDivisors A) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp_ht _
  have hcommLoc : ∀ x : W.presheaf.stalk y,
      eFracZ (algebraMap (W.presheaf.stalk y) W.functionField x) =
        algebraMap (Localization.AtPrime p) (FractionRing A) (eLoc x) := by
    intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    dsimp only
    have hs0 : algebraMap A (FractionRing A) s.1 ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s.2)
        (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))
    apply mul_left_cancel₀ hs0
    have heFracA : ∀ r : A, eFracZ (algebraMap A W.functionField r) = algebraMap A (FractionRing A) r :=
      fun r => AlgEquiv.commutes
        (IsLocalization.algEquiv (nonZeroDivisors A) W.functionField (FractionRing A)) r
    have hsp : ∀ r : A, algebraMap (W.presheaf.stalk y) W.functionField
        (algebraMap A (W.presheaf.stalk y) r) = algebraMap A W.functionField r := fun r =>
      TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes hyz r
    have heLoc_r : ∀ r : A, eLoc (algebraMap A (W.presheaf.stalk y) r) =
        algebraMap A (Localization.AtPrime p) r := fun r => AlgEquiv.commutes _ r
    calc algebraMap A (FractionRing A) s.1 *
          eFracZ (algebraMap (W.presheaf.stalk y) W.functionField
            (IsLocalization.mk' (W.presheaf.stalk y) a s))
        = eFracZ (algebraMap A W.functionField s.1) *
          eFracZ (algebraMap (W.presheaf.stalk y) W.functionField
            (IsLocalization.mk' (W.presheaf.stalk y) a s)) := by rw [heFracA s.1]
      _ = eFracZ (algebraMap (W.presheaf.stalk y) W.functionField
            (algebraMap A (W.presheaf.stalk y) s.1 *
              IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [← hsp s.1, ← map_mul, ← map_mul]
      _ = eFracZ (algebraMap A W.functionField a) := by rw [IsLocalization.mk'_spec', hsp a]
      _ = algebraMap A (FractionRing A) a := heFracA a
      _ = algebraMap (Localization.AtPrime p) (FractionRing A)
            (eLoc (algebraMap A (W.presheaf.stalk y) s.1 *
              IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [IsLocalization.mk'_spec', heLoc_r a,
            ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p)]
      _ = algebraMap A (FractionRing A) s.1 *
            algebraMap (Localization.AtPrime p) (FractionRing A)
              (eLoc (IsLocalization.mk' (W.presheaf.stalk y) a s)) := by
          rw [map_mul, map_mul, heLoc_r s.1,
            ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p)]
  obtain ⟨u, hu, -⟩ := existsUnique_unit_tameRatio A p hp_ht
    (Units.map eFracZ.toMonoidHom f) (Units.map eFracZ.toMonoidHom g)
  let v : (W.presheaf.stalk y)ˣ := Units.map eLoc.symm.toMonoidHom u
  have hord_f : Ring.ordFrac (Localization.AtPrime p) (eFracZ (f : W.functionField)) =
      Ring.ordFrac (W.presheaf.stalk y) (f : W.functionField) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eLoc eFracZ.toRingHom hcommLoc (f : W.functionField)
  have hord_g : Ring.ordFrac (Localization.AtPrime p) (eFracZ (g : W.functionField)) =
      Ring.ordFrac (W.presheaf.stalk y) (g : W.functionField) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eLoc eFracZ.toRingHom hcommLoc (g : W.functionField)
  have hv : algebraMap (W.presheaf.stalk y) W.functionField v.val =
      (g : W.functionField) ^
        WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (f : W.functionField)) /
      (f : W.functionField) ^
        WithZero.log (Ring.ordFrac (W.presheaf.stalk y) (g : W.functionField)) := by
    apply eFracZ.injective
    rw [hcommLoc v.val]
    have hev : eLoc v.val = u.val := eLoc.apply_symm_apply u.val
    rw [hev, hu]
    change (eFracZ (g : W.functionField)) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (eFracZ (f : W.functionField))) /
      (eFracZ (f : W.functionField)) ^
        WithZero.log (Ring.ordFrac (Localization.AtPrime p) (eFracZ (g : W.functionField))) = _
    rw [hord_f, hord_g, map_div₀, map_zpow₀, map_zpow₀]
  rw [tameSymbolTerm_eq_of_eq A p hp_ht _ _ u hu]
  have hNZD_p : (nonZeroDivisors (A ⧸ p)).map eQuot.toMonoidHom =
      nonZeroDivisors (T.presheaf.stalk z₀) := by
    ext x
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun h => ha (eQuot.injective (h.trans (map_zero eQuot).symm))
    · intro hx
      exact ⟨eQuot.symm x, fun h => hx (by simpa using congrArg eQuot h), eQuot.apply_symm_apply x⟩
  let eRes : p.ResidueField ≃+* T.functionField :=
    IsLocalization.ringEquivOfRingEquiv p.ResidueField T.functionField eQuot hNZD_p
  have hcommRes : ∀ x : A ⧸ p,
      eRes (algebraMap (A ⧸ p) p.ResidueField x) =
        algebraMap (T.presheaf.stalk z₀) T.functionField (eQuot x) := fun x =>
    IsLocalization.ringEquivOfRingEquiv_eq hNZD_p x
  have hres_match : (rT : T.functionField) =
      eRes (IsLocalRing.residue (Localization.AtPrime p) u.val) := by
    apply (T.residue ξ).hom.injective
    rw [hrT v hv]
    have hξ_nat : W.residue y ≫ (W.residueFieldCongr hgen).inv ≫ j.residueFieldMap ξ =
        (W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ ≫
          T.residue ξ := by
      have haux : ∀ {y' : W} (hy' : j ξ = y'),
          W.residue y' ≫ (W.residueFieldCongr hy').inv ≫ j.residueFieldMap ξ =
            (W.presheaf.stalkCongr (Inseparable.of_eq hy'.symm)).hom ≫ j.stalkMap ξ ≫
              T.residue ξ := by
        rintro _ rfl
        simpa using Scheme.residue_residueFieldMap j ξ
      exact haux hgen
    have hnat_v := congrArg (fun f => f.hom v.val) hξ_nat
    change (j.residueFieldMap ξ).hom ((W.residueFieldCongr hgen).inv.hom ((W.residue y).hom v.val)) =
      (T.residue ξ).hom
        (((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom v.val) at hnat_v
    rw [hnat_v]
    congr 1
    obtain ⟨⟨a, s⟩, hv_mk⟩ := IsLocalization.mk'_surjective p.primeCompl v.val
    dsimp only at hv_mk
    have hu_mk : u.val = IsLocalization.mk' (Localization.AtPrime p) a s := by
      have : eLoc v.val = u.val := eLoc.apply_symm_apply u.val
      rw [← this, ← hv_mk]
      have hs_eq : eLoc (algebraMap A (W.presheaf.stalk y) s.1) =
          algebraMap A (Localization.AtPrime p) s.1 :=
        AlgEquiv.commutes (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y)
          (Localization.AtPrime p)) s.1
      have ha_eq : eLoc (algebraMap A (W.presheaf.stalk y) a) =
          algebraMap A (Localization.AtPrime p) a :=
        AlgEquiv.commutes (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y)
          (Localization.AtPrime p)) a
      have hunit : IsUnit (algebraMap A (Localization.AtPrime p) s.1) :=
        IsLocalization.map_units (Localization.AtPrime p) s
      apply hunit.mul_left_cancel
      rw [← hs_eq, ← map_mul, IsLocalization.mk'_spec', ha_eq, hs_eq, IsLocalization.mk'_spec']
    rw [← hv_mk, hu_mk]
    have hmap_a : ∀ r : A,
        ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom
            (algebraMap A (W.presheaf.stalk y) r) =
          eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) r)) := fun r => by
      have h1 : IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) r) =
          algebraMap (A ⧸ p) p.ResidueField (Ideal.Quotient.mk p r) := by
        rw [Ideal.algebraMap_quotient_residueField_mk p r]; rfl
      rw [h1, hcommRes]
      change ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom
          ((W.presheaf.stalkSpecializes hyz).hom r) = _
      rw [← hsq r]
      rfl
    have hs_ne : eRes (IsLocalRing.residue (Localization.AtPrime p)
        (algebraMap A (Localization.AtPrime p) s.1)) ≠ 0 :=
      ((IsLocalization.map_units (Localization.AtPrime p) s).map
        (eRes.toRingHom.comp (IsLocalRing.residue (Localization.AtPrime p)))).ne_zero
    apply mul_left_cancel₀ hs_ne
    calc eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) s.1)) *
          ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom
            (IsLocalization.mk' (W.presheaf.stalk y) a s)
        = ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom
            (algebraMap A (W.presheaf.stalk y) s.1 *
              IsLocalization.mk' (W.presheaf.stalk y) a s) := by
          rw [← hmap_a s.1, ← map_mul]
      _ = ((W.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom ≫ j.stalkMap ξ).hom
            (algebraMap A (W.presheaf.stalk y) a) := by rw [IsLocalization.mk'_spec']
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) a)) := hmap_a a
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) s.1 *
              IsLocalization.mk' (Localization.AtPrime p) a s)) := by rw [IsLocalization.mk'_spec']
      _ = eRes (IsLocalRing.residue (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) s.1)) *
          eRes (IsLocalRing.residue (Localization.AtPrime p)
            (IsLocalization.mk' (Localization.AtPrime p) a s)) := by rw [map_mul, map_mul]
  rw [hres_match, show ∀ k, Ring.ordFrac _ (eRes k) = Ring.ordFrac _ k from
    TauCeti.Ring.ordFrac_map_of_ringEquiv eQuot eRes.toRingHom hcommRes]

/-- **Bridge lemma (finite sum over codimension-one components):** on a normal integral scheme `W`
locally of finite type over a field `K`, for any codimension-two point `z : W` and any finite set
`S₀` of codimension-one points containing the supports of `div f` and `div g`, the sum at `z` of
`(cycleComponentι W y)_* div(tameResidue W y f g)` over `y ∈ S₀` equals
`tameSymbolSum (W.presheaf.stalk z) f_z g_z`. -/
theorem finset_sum_cycleComponent_eq_tameSymbolSum (K : Type u) [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [LocallyOfFiniteType (W ↘ Spec (.of K))]
    [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    (z : W) (hz : Order.coheight z = 2) (f g : W.functionFieldˣ)
    (S₀ : Finset W) (hS₀_coh : ∀ y ∈ S₀, Order.coheight y = 1)
    (hS₀_supp : ∀ y : W, (W.ord (f : W.functionField) y ≠ 0 ∨ W.ord (g : W.functionField) y ≠ 0) →
      y ∈ S₀) :
    haveI : IsNoetherianRing (W.presheaf.stalk z) := inferInstance
    haveI : IsIntegrallyClosed (W.presheaf.stalk z) := inferInstance
    haveI : Ring.KrullDimLE 2 (W.presheaf.stalk z) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
    let eFracZ : W.functionField ≃+* FractionRing (W.presheaf.stalk z) :=
      (IsLocalization.algEquiv (nonZeroDivisors (W.presheaf.stalk z))
        W.functionField (FractionRing (W.presheaf.stalk z))).toRingEquiv
    (∑ y : S₀,
      haveI : IsLocallyNoetherian (cycleComponent W y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1)
      AlgebraicCycle.map (cycleComponentι W y.1) height height
        (AlgebraicCycle.div (tameResidue W y.1 (hS₀_coh y.1 y.2) f g)) z) =
      tameSymbolSum (W.presheaf.stalk z)
        (Units.map eFracZ.toMonoidHom f) (Units.map eFracZ.toMonoidHom g) := by
  classical
  dsimp only
  have : Ring.KrullDimLE 2 (W.presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
  let A := W.presheaf.stalk z
  let eFracZ : W.functionField ≃+* FractionRing A :=
    (IsLocalization.algEquiv (nonZeroDivisors A) W.functionField (FractionRing A)).toRingEquiv
  let fz := Units.map eFracZ.toMonoidHom f
  let gz := Units.map eFracZ.toMonoidHom g
  -- Map `y ∈ S₀` with `y ⤳ z` to height-1 primes of `A`.
  let toPrime : {y : S₀ // y.1 ⤳ z} → {p : Ideal A // p.IsPrime ∧ p.height = 1} := fun y =>
    let p : Ideal A :=
      (IsLocalRing.maximalIdeal (W.presheaf.stalk y.1.1)).comap
        (W.presheaf.stalkSpecializes y.2).hom
    ⟨p, inferInstance, by
      let : Algebra A (W.presheaf.stalk y.1.1) := (W.presheaf.stalkSpecializes y.2).hom.toAlgebra
      have hloc := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes y.2
      have heq : ringKrullDim (W.presheaf.stalk y.1.1) = ringKrullDim (Localization.AtPrime p) :=
        ringKrullDim_eq_of_ringEquiv
          (IsLocalization.algEquiv p.primeCompl (W.presheaf.stalk y.1.1) (Localization.AtPrime p)).toRingEquiv
      have h1 := ringKrullDim_stalk_eq_coheight (X := W) y.1.1
      rw [hS₀_coh y.1.1 y.1.2, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
      exact_mod_cast h1⟩
  have htoPrime_inj : Function.Injective toPrime := by
    intro y₁ y₂ heq
    have h12 : y₁.1.1 ⤳ y₂.1.1 :=
      TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
        y₁.2 y₂.2 (le_of_eq (congrArg Subtype.val heq))
    have h21 : y₂.1.1 ⤳ y₁.1.1 :=
      TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
        y₂.2 y₁.2 (le_of_eq (congrArg Subtype.val heq).symm)
    exact Subtype.ext (Subtype.ext (h12.antisymm h21).eq)
  -- Split LHS sum by `y.1 ⤳ z`; terms with `¬ y.1 ⤳ z` vanish because `z ∉ range (cycleComponentι W y)`.
  have hzero_not_spec : ∀ y : S₀, ¬ (y.1 ⤳ z) →
      (haveI : IsLocallyNoetherian (cycleComponent W y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1)
       AlgebraicCycle.map (cycleComponentι W y.1) height height
         (AlgebraicCycle.div (tameResidue W y.1 (hS₀_coh y.1 y.2) f g)) z) = 0 := by
    intro y hnot
    have : IsLocallyNoetherian (cycleComponent W y.1) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1)
    let : (cycleComponent W y.1).Over (Spec (.of K)) := ⟨cycleComponentι W y.1 ≫ W ↘ Spec (.of K)⟩
    have : (cycleComponentι W y.1).IsOver (Spec (.of K)) := ⟨rfl⟩
    have : LocallyOfFiniteType (cycleComponent W y.1 ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (cycleComponentι W y.1 ≫ W ↘ Spec (.of K)))
    rw [AlgebraicCycle.map_height_apply K]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun w hw => ?_
    exfalso
    apply hnot
    have hgen : cycleComponentι W y.1 (genericPoint (cycleComponent W y.1)) = y.1 :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y.1
    have hsp : cycleComponentι W y.1 (genericPoint (cycleComponent W y.1)) ⤳
        cycleComponentι W y.1 w :=
      (genericPoint_specializes w).map (cycleComponentι W y.1).continuous
    rw [hgen] at hsp
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
    exact hw ▸ hsp
  -- Every height-1 prime `p` of `A` with nonzero `tameSymbolTerm A p _ fz gz` is in the image of `toPrime`.
  have hsupp_in_range : ∀ p : {p : Ideal A // p.IsPrime ∧ p.height = 1},
      (haveI : p.1.IsPrime := p.2.1; tameSymbolTerm A p.1 p.2.2 fz gz) ≠ 0 →
      p ∈ Finset.univ.image toPrime := by
    intro p hpne
    have : p.1.IsPrime := p.2.1
    obtain ⟨y, hy_coh, hyz, hp_eq⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq p.1
    have hy1 : Order.coheight y = 1 := hy_coh.trans p.2.2
    have hy_mem : y ∈ S₀ := by
      apply hS₀_supp y
      by_contra! hboth
      have hterm := tameSymbolTerm_eq_ord_cycleComponent K hy1 hz hyz f g
      have hord_f0 : W.ord (f : W.functionField) y = 0 := hboth.1
      have hord_g0 : W.ord (g : W.functionField) y = 0 := hboth.2
      have : IsDiscreteValuationRing (W.presheaf.stalk y) :=
        IsNormalScheme.isDiscreteValuationRing_stalk y hy1
      rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy1 _ f.ne_zero] at hord_f0
      rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy1 _ g.ne_zero] at hord_g0
      have hres1 : tameResidue W y hy1 f g = 1 := by
        rw [tameResidue_eq_of_eq W y hy1 f g 1 (by simp [hord_f0, hord_g0])]
        simp
      have : IsLocallyNoetherian (cycleComponent W y) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y)
      let : (cycleComponent W y).Over (Spec (.of K)) := ⟨cycleComponentι W y ≫ W ↘ Spec (.of K)⟩
      have : (cycleComponentι W y).IsOver (Spec (.of K)) := ⟨rfl⟩
      have : LocallyOfFiniteType (cycleComponent W y ↘ Spec (.of K)) :=
        inferInstanceAs (LocallyOfFiniteType (cycleComponentι W y ≫ W ↘ Spec (.of K)))
      have hdiv0 : AlgebraicCycle.map (cycleComponentι W y) height height
          (AlgebraicCycle.div (tameResidue W y hy1 f g)) z = 0 := by
        rw [hres1, AlgebraicCycle.div_one, AlgebraicCycle.map_height_apply K]
        simp
      rw [hdiv0] at hterm
      apply hpne
      rcases p with ⟨pI, hpP, hpH⟩
      dsimp only at hp_eq ⊢
      subst hp_eq
      exact hterm.symm
    exact Finset.mem_image.mpr ⟨⟨⟨y, hy_mem⟩, hyz⟩, Finset.mem_univ _, Subtype.ext hp_eq⟩
  -- Assemble the finite sum equality.
  rw [tameSymbolSum_eq_subtype, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image toPrime)
    (fun p hp => hsupp_in_range p hp), Finset.sum_image (fun x _ y _ h => htoPrime_inj h)]
  have hsplit : (∑ y : S₀,
      haveI : IsLocallyNoetherian (cycleComponent W y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1)
      AlgebraicCycle.map (cycleComponentι W y.1) height height
        (AlgebraicCycle.div (tameResidue W y.1 (hS₀_coh y.1 y.2) f g)) z) =
      ∑ y : {y : S₀ // y.1 ⤳ z},
        haveI : IsLocallyNoetherian (cycleComponent W y.1.1) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1.1)
        AlgebraicCycle.map (cycleComponentι W y.1.1) height height
          (AlgebraicCycle.div (tameResidue W y.1.1 (hS₀_coh y.1.1 y.1.2) f g)) z := by
    have hsub : (∑ y : S₀,
        haveI : IsLocallyNoetherian (cycleComponent W y.1) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1)
        AlgebraicCycle.map (cycleComponentι W y.1) height height
          (AlgebraicCycle.div (tameResidue W y.1 (hS₀_coh y.1 y.2) f g)) z) =
        ∑ y ∈ Finset.univ.filter (fun y : S₀ => y.1 ⤳ z),
          haveI : IsLocallyNoetherian (cycleComponent W y.1) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι W y.1)
          AlgebraicCycle.map (cycleComponentι W y.1) height height
            (AlgebraicCycle.div (tameResidue W y.1 (hS₀_coh y.1 y.2) f g)) z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rfl
      · exact hzero_not_spec y h
    rw [hsub]
    refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsplit]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact tameSymbolTerm_eq_ord_cycleComponent K (hS₀_coh y.1.1 y.1.2) hz y.2 f g

open scoped Classical in
/-- The common-order induction measure of two elements `a, b` of a Noetherian integrally closed
domain `A`: the sum of `ord_{A_p}(a) + ord_{A_p}(b)` over all height-one primes `p` containing both
`a` and `b` (an infinite order counts as `0`, and an infinite sum is `0`). -/
private noncomputable def commonOrderMeasure (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (a b : A) : ℕ :=
  ∑ᶠ p : {p : Ideal A // p.IsPrime ∧ p.height = 1},
    haveI : p.1.IsPrime := p.2.1
    haveI : IsDiscreteValuationRing (Localization.AtPrime p.1) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p.2.2 _
    if a ∈ p.1 ∧ b ∈ p.1 then
      (Ring.ord (Localization.AtPrime p.1) (algebraMap A (Localization.AtPrime p.1) a)).toNat +
      (Ring.ord (Localization.AtPrime p.1) (algebraMap A (Localization.AtPrime p.1) b)).toNat
    else 0

open scoped Classical in
/-- Finite support of the terms defining `commonOrderMeasure` when `a ≠ 0`. -/
private theorem commonOrderMeasure_hasFiniteSupport (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {a : A} (ha : a ≠ 0) (b : A) :
    Function.HasFiniteSupport (fun p : {p : Ideal A // p.IsPrime ∧ p.height = 1} =>
      haveI : p.1.IsPrime := p.2.1
      haveI : IsDiscreteValuationRing (Localization.AtPrime p.1) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p.2.2 _
      if a ∈ p.1 ∧ b ∈ p.1 then
        (Ring.ord (Localization.AtPrime p.1) (algebraMap A (Localization.AtPrime p.1) a)).toNat +
        (Ring.ord (Localization.AtPrime p.1) (algebraMap A (Localization.AtPrime p.1) b)).toNat
      else 0) := by
  have hfin_min : (Ideal.span {a}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (R := A) (Ideal.span {a})
  have hfin_a : {p : {p : Ideal A // p.IsPrime ∧ p.height = 1} | a ∈ p.1}.Finite := by
    refine (hfin_min.preimage Subtype.val_injective.injOn).subset fun p hp => ?_
    refine ⟨⟨p.2.1, (Ideal.span_singleton_le_iff_mem _).mpr hp⟩, fun r ⟨hrP, har⟩ hrp => ?_⟩
    by_contra hlt
    have hrlt : r < p.1 := lt_of_le_of_ne hrp fun heq => hlt (heq ▸ le_rfl)
    have hrbot : r ≠ ⊥ := fun h0 => ha (Ideal.mem_bot.mp (h0 ▸ (Ideal.span_singleton_le_iff_mem _).mp har))
    have h2 : (2 : ℕ∞) ≤ p.1.height := by
      have : p.1.IsPrime := p.2.1
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; exact bot_le
        _ ≤ r.height + 1 := by gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hrbot)
        _ ≤ p.1.height := Ideal.height_add_one_le_of_lt_of_isPrime hrlt
    rw [p.2.2] at h2
    exact absurd h2 (by decide)
  refine hfin_a.subset fun p hp => ?_
  by_contra hna
  apply hp
  change (if a ∈ p.1 ∧ b ∈ p.1 then _ else 0) = 0
  have hna' : a ∉ p.1 := hna
  simp [hna']

/-- In a discrete valuation ring `D`, every nonzero nonunit has `1 ≤ (Ring.ord D x).toNat`. -/
private theorem one_le_toNat_ringOrd_of_mem_maximalIdeal {D : Type u} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] {x : D} (hx0 : x ≠ 0) (hxm : x ∈ IsLocalRing.maximalIdeal D) :
    1 ≤ (Ring.ord D x).toNat := by
  have hfin : Ring.ord D x ≠ ⊤ := Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hx0)
  have hne0 : Ring.ord D x ≠ 0 := by
    intro h0
    have hsub : Subsingleton (D ⧸ Ideal.span {x}) := Module.length_eq_zero_iff.mp h0
    have h10 : (1 : D ⧸ Ideal.span {x}) = 0 := Subsingleton.elim 1 0
    have h1mem : (1 : D) ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp h10
    have hunit : IsUnit x := isUnit_iff_exists_inv.mpr (by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1mem
      exact ⟨c, hc.symm⟩)
    exact (IsLocalRing.mem_maximalIdeal x).mp hxm hunit
  have hpos : 0 < (Ring.ord D x).toNat := by
    by_contra hle
    push Not at hle
    have hto : (Ring.ord D x).toNat = 0 := Nat.eq_zero_of_le_zero hle
    exact hne0 (by rw [← ENat.natCast_toNat hfin, hto]; rfl)
  exact hpos

/-- For an integral scheme `Y`, the canonical morphism `Spec κ(Y) ⟶ Y` is affine: the preimage
of any nonempty open is `⊤` (hence affine) and the preimage of `⊥` is `⊥` (hence affine). -/
lemma isAffineHom_fromSpecStalk_genericPoint (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] :
    IsAffineHom (Y.fromSpecStalk (genericPoint Y)) :=
  ⟨fun U _ => by
    by_cases hU : (U : Set Y).Nonempty
    · have htop : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ := by
        ext x
        have hx : Y.fromSpecStalk (genericPoint Y) x = genericPoint Y := by
          have : Subsingleton (PrimeSpectrum (Y.presheaf.stalk (genericPoint Y))) :=
            inferInstance
          rw [Subsingleton.elim x (IsLocalRing.closedPoint (Y.presheaf.stalk (genericPoint Y)))]
          exact Scheme.fromSpecStalk_closedPoint
        change Y.fromSpecStalk (genericPoint Y) x ∈ U ↔ True
        rw [hx, iff_true]
        have : Nonempty U := TopologicalSpace.Opens.nonempty_coeSort.mpr hU
        exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U
      rw [htop]
      exact isAffineOpen_top _
    · have hbot : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊥ := by
        ext x
        exact ⟨fun hx => hU ⟨_, hx⟩, fun hx => False.elim hx⟩
      rw [hbot]
      exact isAffineOpen_bot _⟩

/-- Helper for arithmetic in `WithBot ℕ∞`: if `k + a = m` in `WithBot ℕ∞`, then `a = m - k` in `ℕ∞`. -/
private lemma enat_eq_sub_of_add_eq_withBot {a : ℕ∞} {k m : ℕ}
    (h : ((k : ℕ∞) : WithBot ℕ∞) + (a : WithBot ℕ∞) = ((m : ℕ∞) : WithBot ℕ∞)) :
    a = ((m - k : ℕ) : ℕ∞) := by
  cases a with
  | top =>
    have htop : ((k : ℕ∞) : WithBot ℕ∞) + (⊤ : ℕ∞) = (⊤ : WithBot ℕ∞) := by
      rw [← WithBot.coe_add, add_top]; rfl
    rw [htop] at h
    exact absurd (WithBot.coe_inj.mp h) (ENat.top_ne_natCast m)
  | coe n =>
    have hnat : k + n = m := by
      have h1 : ((k + n : ℕ) : ℕ∞) = (m : ℕ∞) := by
        apply WithBot.coe_inj.mp
        simpa [WithBot.coe_add, Nat.cast_add] using h
      exact Nat.cast_inj.mp h1
    have : n = m - k := by omega
    rw [this]


/-- If `φ : B →+* R'` is an integral ring homomorphism, `P` is a prime ideal of `R'`, and
`B ⧸ P.comap φ` is a field, then `P` is a maximal ideal of `R'`. -/
private lemma isMaximal_of_finite_quotient_isField {B R' : Type u} [CommRing B] [CommRing R']
    (φ : B →+* R') (hint : φ.IsIntegral) {P : Ideal R'} [P.IsPrime]
    (hF : IsField (B ⧸ P.comap φ)) : P.IsMaximal := by
  let p_w : Ideal B := P.comap φ
  let : Algebra B R' := φ.toAlgebra
  have : Algebra.IsIntegral B R' := ⟨fun x => hint x⟩
  let ιq : (B ⧸ p_w) →+* (R' ⧸ P) := Ideal.quotientMap P φ le_rfl
  let : Algebra (B ⧸ p_w) (R' ⧸ P) := ιq.toAlgebra
  have hιq_inj : Function.Injective ιq := by
    refine (RingHom.injective_iff_ker_eq_bot ιq).mpr ?_
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [RingHom.mem_ker] at hy
    have hb : φ b ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hy
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have hιq_int : Algebra.IsIntegral (B ⧸ p_w) (R' ⧸ P) := ⟨fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, hf_monic, hfx⟩ := Algebra.IsIntegral.isIntegral (R := B) x
    refine ⟨f.map (Ideal.Quotient.mk p_w), hf_monic.map _, ?_⟩
    have h1 : Polynomial.aeval (Ideal.Quotient.mk P x) (f.map (Ideal.Quotient.mk p_w)) =
        Ideal.Quotient.mk P (Polynomial.aeval x f) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      have hcomp : ιq.comp (Ideal.Quotient.mk p_w) = (Ideal.Quotient.mk P).comp φ := by
        ext b; rfl
      rw [show algebraMap (B ⧸ p_w) (R' ⧸ P) = ιq from rfl, hcomp]
      exact (Polynomial.hom_eval₂ f φ (Ideal.Quotient.mk P) x).symm
    rw [← Polynomial.aeval_def, h1, Polynomial.aeval_def, hfx, map_zero]⟩
  have hF_P : IsField (R' ⧸ P) :=
    (Algebra.IsIntegral.isField_iff_isField hιq_inj).mp hF
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hF_P

/-- If `algebraMap K L` is bijective between fields, the field norm `Algebra.norm K x` is the
inverse of `algebraMap K L` applied to `x`. -/
lemma algebraNorm_eq_symm_of_bijective {K L : Type u} [Field K] [Field L] [Algebra K L]
    (hbij : Function.Bijective (algebraMap K L)) (x : L) :
    Algebra.norm K x = (RingEquiv.ofBijective (algebraMap K L) hbij).symm x := by
  let e : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
  let eL : K ≃ₗ[K] L :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c y => by
        change algebraMap K L (c * y) = c • algebraMap K L y
        rw [map_mul, Algebra.smul_def] }
  have hfin : Module.finrank K L = 1 := by
    rw [← LinearEquiv.finrank_eq eL, Module.finrank_self]
  have hx : x = algebraMap K L (e.symm x) := (e.apply_symm_apply x).symm
  conv_lhs => rw [hx]
  rw [Algebra.norm_algebraMap, hfin, pow_one]

/-- The blowup `Proj(R[It])` of a domain `R` along `I = (a₀, b₀)` with `a₀, b₀ ≠ 0` is integral. -/
private lemma blowup_isIntegral (R : Type u) [CommRing R] [IsDomain R]
    (a₀ b₀ : R) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    AlgebraicGeometry.IsIntegral (Proj (reesAlgebra.grade (Ideal.span ({a₀, b₀} : Set R)))) := by
  let I : Ideal R := Ideal.span ({a₀, b₀} : Set R)
  let S : Scheme.{u} := Spec (.of R)
  let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
  let π : Y ⟶ S := Proj.toSpecZero (reesAlgebra.grade I) ≫
    Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom
  have ha₀I : a₀ ∈ I := Ideal.subset_span (by simp)
  have hb₀I : b₀ ∈ I := Ideal.subset_span (by simp)
  let B₁ := I.affineBlowup a₀ (Localization.Away a₀)
  let B₂ := I.affineBlowup b₀ (Localization.Away b₀)
  let ι₁ : Spec (.of B₁) ⟶ Y := affineBlowupι (Localization.Away a₀) ha₀I
  let ι₂ : Spec (.of B₂) ⟶ Y := affineBlowupι (Localization.Away b₀) hb₀I
  have hcoverY : ι₁.opensRange ⊔ ι₂.opensRange = ⊤ := by
    let s : Fin 2 → R := ![a₀, b₀]
    have hs : Ideal.span (Set.range s) = I := by
      congr 1; ext x; constructor
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp [s]
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    have hsup := iSup_opensRange_affineBlowupι (I := I) hs
    rw [eq_top_iff] at hsup ⊢
    intro y hy
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hsup hy)
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have hdom_away : ∀ r : R, r ≠ 0 → IsDomain (Localization.Away r) := fun r hr =>
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers r)
      (Localization.Away r) (by rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hr))
  have : IsDomain (Localization.Away a₀) := hdom_away a₀ ha₀
  have : IsDomain (Localization.Away b₀) := hdom_away b₀ hb₀
  have : IsDomain B₁ := inferInstance
  have : IsDomain B₂ := inferInstance
  have hπ_iso_ab : IsIso (π ∣_ (PrimeSpectrum.basicOpen (a₀ * b₀) : S.Opens)) := by
    refine isIso_morphismRestrict_toSpecZero_reesAlgebra_of_disjoint_zeroLocus ?_
    refine Set.disjoint_left.mpr fun P hP hPI => ?_
    exact hP (Ideal.mul_mem_right b₀ P.asIdeal (hPI ha₀I))
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    have hx' : x ∈ ι₁.opensRange ⊔ ι₂.opensRange := hcoverY ▸ trivial
    rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hred : _root_.IsReduced ((Spec (.of B₁)).presheaf.stalk w) := inferInstance
      refine ⟨fun a ⟨n, hn⟩ => ?_⟩
      have h0 : (ι₁.stalkMap w).hom a = 0 :=
        IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩
      exact (asIso (ι₁.stalkMap w)).commRingCatIsoToRingEquiv.injective (h0.trans (map_zero _).symm)
    · have hred : _root_.IsReduced ((Spec (.of B₂)).presheaf.stalk w) := inferInstance
      refine ⟨fun a ⟨n, hn⟩ => ?_⟩
      have h0 : (ι₂.stalkMap w).hom a = 0 :=
        IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩
      exact (asIso (ι₂.stalkMap w)).commRingCatIsoToRingEquiv.injective (h0.trans (map_zero _).symm)
  have : AlgebraicGeometry.IsReduced Y := isReduced_of_isReduced_stalk Y
  have : IrreducibleSpace Y := by
    have hne_inter : ((ι₁.opensRange : Set Y) ∩ (ι₂.opensRange : Set Y)).Nonempty := by
      let Uab : S.Opens := PrimeSpectrum.basicOpen (a₀ * b₀)
      let ηS : Uab := ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => mul_ne_zero ha₀ hb₀ (Ideal.mem_bot.mp h)⟩
      let y0 : Y := (π ⁻¹ᵁ Uab).ι ((asIso (π ∣_ Uab)).inv ηS)
      have hy0_pre : π y0 ∈ Uab := ((asIso (π ∣_ Uab)).inv ηS).2
      have hy0_a : y0 ∈ π ⁻¹ᵁ (PrimeSpectrum.basicOpen a₀ : S.Opens) := fun h =>
        hy0_pre (Ideal.mul_mem_right b₀ _ h)
      have hy0_b : y0 ∈ π ⁻¹ᵁ (PrimeSpectrum.basicOpen b₀ : S.Opens) := fun h =>
        hy0_pre (Ideal.mul_mem_left _ a₀ h)
      have hsub1 : π ⁻¹ᵁ (PrimeSpectrum.basicOpen a₀ : S.Opens) ≤ ι₁.opensRange := by
        rw [← affineBlowupι_image_basicOpen (Localization.Away a₀) ha₀I]
        exact fun x ⟨w, _, hw⟩ => ⟨w, hw⟩
      have hsub2 : π ⁻¹ᵁ (PrimeSpectrum.basicOpen b₀ : S.Opens) ≤ ι₂.opensRange := by
        rw [← affineBlowupι_image_basicOpen (Localization.Away b₀) hb₀I]
        exact fun x ⟨w, _, hw⟩ => ⟨w, hw⟩
      exact ⟨y0, hsub1 hy0_a, hsub2 hy0_b⟩
    have hirr1 : IsIrreducible (ι₁.opensRange : Set Y) := by
      rw [show (ι₁.opensRange : Set Y) = ι₁ '' Set.univ by simp]
      exact (IrreducibleSpace.isIrreducible_univ (X := Spec (.of B₁))).image ι₁
        ι₁.continuous.continuousOn
    have hirr2 : IsIrreducible (ι₂.opensRange : Set Y) := by
      rw [show (ι₂.opensRange : Set Y) = ι₂ '' Set.univ by simp]
      exact (IrreducibleSpace.isIrreducible_univ (X := Spec (.of B₂))).image ι₂
        ι₂.continuous.continuousOn
    have hcov : (ι₁.opensRange : Set Y) ∪ (ι₂.opensRange : Set Y) = Set.univ := by
      ext y; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
      have hy : y ∈ ι₁.opensRange ⊔ ι₂.opensRange := hcoverY ▸ trivial
      exact hy
    exact
      { toNonempty := ⟨hne_inter.some⟩
        isPreirreducible_univ := fun U V hU hV ⟨u, _, hu⟩ ⟨v, _, hv⟩ => by
          have hopen_inter : IsOpen ((ι₁.opensRange : Set Y) ∩ (ι₂.opensRange : Set Y)) :=
            ι₁.opensRange.isOpen.inter ι₂.opensRange.isOpen
          have hU_meet : ∀ (O : Set Y), IsOpen O → O.Nonempty →
              (O ∩ ((ι₁.opensRange : Set Y) ∩ (ι₂.opensRange : Set Y))).Nonempty := by
            intro O hO ⟨x, hx⟩
            rcases (hcov ▸ trivial : x ∈ (ι₁.opensRange : Set Y) ∪ (ι₂.opensRange : Set Y)) with hx1 | hx2
            · obtain ⟨w, -, hwO, hw12⟩ := hirr1.isPreirreducible O
                ((ι₁.opensRange : Set Y) ∩ (ι₂.opensRange : Set Y)) hO hopen_inter
                ⟨x, hx1, hx⟩ ⟨hne_inter.some, hne_inter.some_mem.1, hne_inter.some_mem⟩
              exact ⟨w, hwO, hw12⟩
            · obtain ⟨w, -, hwO, hw12⟩ := hirr2.isPreirreducible O
                ((ι₁.opensRange : Set Y) ∩ (ι₂.opensRange : Set Y)) hO hopen_inter
                ⟨x, hx2, hx⟩ ⟨hne_inter.some, hne_inter.some_mem.2, hne_inter.some_mem⟩
              exact ⟨w, hwO, hw12⟩
          obtain ⟨u', hu'U, hu'1, _⟩ := hU_meet U hU ⟨u, hu⟩
          obtain ⟨v', hv'V, hv'1, _⟩ := hU_meet V hV ⟨v, hv⟩
          obtain ⟨w, -, hwU, hwV⟩ := hirr1.isPreirreducible U V hU hV
            ⟨u', hu'1, hu'U⟩ ⟨v', hv'1, hv'V⟩
          exact ⟨w, trivial, hwU, hwV⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Over any basic open `D(s)` of `Spec R` where `s * v₀ = c * u₀` with `Ideal.span {u₀, v₀} = I`,
the normalized blowup `ρ = ν ≫ π : Yn ⟶ Spec R` is an isomorphism. -/
private lemma blowup_normalization_isIso_basicOpen (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (a₀ b₀ : R) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (u₀ v₀ : R) (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hI_eq : Ideal.span ({u₀, v₀} : Set R) = Ideal.span ({a₀, b₀} : Set R))
    (s c : R) (hs : s ≠ 0) (hmul : s * v₀ = c * u₀) :
    letI : AlgebraicGeometry.IsIntegral (Proj (reesAlgebra.grade (Ideal.span ({a₀, b₀} : Set R)))) :=
      blowup_isIntegral R a₀ b₀ ha₀ hb₀
    let I : Ideal R := Ideal.span ({a₀, b₀} : Set R)
    let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
    let π : Y ⟶ Spec (.of R) := Proj.toSpecCoeff (reesAlgebra.grade I)
    let ν : (Y.fromSpecStalk (genericPoint Y)).normalization ⟶ Y :=
      (Y.fromSpecStalk (genericPoint Y)).fromNormalization
    IsIso ((ν ≫ π) ∣_ (PrimeSpectrum.basicOpen s : (Spec (.of R)).Opens)) := by
  let : AlgebraicGeometry.IsIntegral (Proj (reesAlgebra.grade (Ideal.span ({a₀, b₀} : Set R)))) :=
    blowup_isIntegral R a₀ b₀ ha₀ hb₀
  let I : Ideal R := Ideal.span ({a₀, b₀} : Set R)
  let S : Scheme.{u} := Spec (.of R)
  let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
  let π : Y ⟶ S := Proj.toSpecZero (reesAlgebra.grade I) ≫
    Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom
  have hπ_eq : Proj.toSpecCoeff (reesAlgebra.grade I) =
      Proj.toSpecZero (reesAlgebra.grade I) ≫
        Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom :=
    TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra I
  let ν : (Y.fromSpecStalk (genericPoint Y)).normalization ⟶ Y :=
    (Y.fromSpecStalk (genericPoint Y)).fromNormalization
  let Us : S.Opens := PrimeSpectrum.basicOpen s
  have hu₀I : u₀ ∈ I := by
    change u₀ ∈ Ideal.span ({a₀, b₀} : Set R)
    rw [← hI_eq]; exact Ideal.subset_span (by simp)
  have hv₀I : v₀ ∈ I := by
    change v₀ ∈ Ideal.span ({a₀, b₀} : Set R)
    rw [← hI_eq]; exact Ideal.subset_span (by simp)
  have hdom_away : ∀ r : R, r ≠ 0 → IsDomain (Localization.Away r) := fun r hr =>
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers r)
      (Localization.Away r) (by rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hr))
  have : IsDomain (Localization.Away u₀) := hdom_away u₀ hu₀
  let Bu := I.affineBlowup u₀ (Localization.Away u₀)
  let ιu : Spec (.of Bu) ⟶ Y := affineBlowupι (Localization.Away u₀) hu₀I
  -- 1. Show `π ⁻¹ᵁ Us ≤ ιu.opensRange`.
  have hle_u : π ⁻¹ᵁ Us ≤ ιu.opensRange := by
    intro y hy
    change y ∈ π ⁻¹ᵁ PrimeSpectrum.basicOpen s at hy
    rw [toSpecZero_reesAlgebra_preimage_basicOpen] at hy
    rw [opensRange_affineBlowupι]
    have hcover_uv : Proj.basicOpen (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne hu₀I) ⊔
        Proj.basicOpen (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne hv₀I) = ⊤ := by
      let sv : Fin 2 → R := ![u₀, v₀]
      have hsv : Ideal.span (Set.range sv) = I := by
        dsimp only [I]; rw [← hI_eq]; congr 1; ext x; constructor
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp [sv]
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      have hsup := iSup_opensRange_affineBlowupι (I := I) hsv
      rw [eq_top_iff] at hsup ⊢
      intro w hw
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hsup hw)
      fin_cases k
      · left; rwa [opensRange_affineBlowupι] at hk
      · right; rwa [opensRange_affineBlowupι] at hk
    rcases (hcover_uv ▸ trivial : y ∈ Proj.basicOpen (reesAlgebra.grade I)
        (reesAlgebra.monomialDegreeOne hu₀I) ⊔
        Proj.basicOpen (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne hv₀I)) with hyu | hyv
    · exact hyu
    · have heq_rees : ((reesAlgebra.gradeZeroEquiv I s : reesAlgebra.grade I 0) : reesAlgebra I) *
          reesAlgebra.monomialDegreeOne hv₀I =
          ((reesAlgebra.gradeZeroEquiv I c : reesAlgebra.grade I 0) : reesAlgebra I) *
          reesAlgebra.monomialDegreeOne hu₀I := by
        ext1
        simp only [Subalgebra.coe_mul, reesAlgebra.coe_gradeZeroEquiv,
          reesAlgebra.coe_monomialDegreeOne, Polynomial.C_mul_monomial, hmul]
      have hmem : y ∈ Proj.basicOpen (reesAlgebra.grade I)
          (((reesAlgebra.gradeZeroEquiv I c : reesAlgebra.grade I 0) : reesAlgebra I) *
            reesAlgebra.monomialDegreeOne hu₀I) :=
        heq_rees ▸ (Proj.basicOpen_mul _ _ _).ge ⟨hy, hyv⟩
      exact ((Proj.basicOpen_mul _ _ _).le hmem).2
  -- 2. Show `π ∣_ Us` is an isomorphism since `Bu_s ≃+* R_s`.
  have hπs : IsIso (π ∣_ Us) := by
    refine π.isIso_morphismRestrict_of_isIso_comp _ hle_u ?_
    rw [affineBlowupι_toSpecZero]
    let Rs := Localization.Away s
    have : IsDomain Rs := hdom_away s hs
    have hpow_u : Submonoid.powers u₀ ≤ nonZeroDivisors R := by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hu₀)
    have hpow_s : Submonoid.powers s ≤ nonZeroDivisors R := by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs)
    let : Algebra (Localization.Away u₀) (FractionRing R) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away u₀) (FractionRing R)
        (Submonoid.powers u₀) (nonZeroDivisors R) hpow_u
    have : IsScalarTower R (Localization.Away u₀) (FractionRing R) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away u₀)
        (FractionRing R) (Submonoid.powers u₀) (nonZeroDivisors R) hpow_u
    have : IsFractionRing (Localization.Away u₀) (FractionRing R) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers u₀) _ _
    let : Algebra Rs (FractionRing R) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe Rs (FractionRing R)
        (Submonoid.powers s) (nonZeroDivisors R) hpow_s
    have : IsScalarTower R Rs (FractionRing R) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le Rs (FractionRing R)
        (Submonoid.powers s) (nonZeroDivisors R) hpow_s
    have : IsFractionRing Rs (FractionRing R) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s) _ _
    have hBu_in_Rs : Bu ≤ Subalgebra.comap
        (IsScalarTower.toAlgHom R (Localization.Away u₀) (FractionRing R))
        (IsScalarTower.toAlgHom R Rs (FractionRing R)).range := by
      dsimp only [Bu]
      rw [Ideal.affineBlowup_eq_adjoin_of_span_eq (s := ({u₀, v₀} : Set R)) hI_eq,
        Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with hxu | hxv
      · subst hxu
        refine ⟨1, ?_⟩
        change algebraMap Rs (FractionRing R) 1 =
          algebraMap (Localization.Away x) (FractionRing R) (TauCeti.Localization.divBy x x)
        rw [map_one]
        have hxF : algebraMap R (FractionRing R) x ≠ 0 := fun h0 =>
          hu₀ (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
        apply mul_left_cancel₀ hxF
        rw [mul_one, IsScalarTower.algebraMap_apply R (Localization.Away x) (FractionRing R),
          ← map_mul, TauCeti.Localization.algebraMap_mul_divBy]
      · subst hxv
        let sPow : Submonoid.powers s := ⟨s, 1, pow_one s⟩
        refine ⟨IsLocalization.mk' Rs c sPow, ?_⟩
        change algebraMap Rs (FractionRing R) (IsLocalization.mk' Rs c sPow) =
          algebraMap (Localization.Away u₀) (FractionRing R) (TauCeti.Localization.divBy x u₀)
        have husF : algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) u₀ ≠ 0 :=
          mul_ne_zero (fun h0 => hs (IsFractionRing.injective R _ (h0.trans (map_zero _).symm)))
            (fun h0 => hu₀ (IsFractionRing.injective R _ (h0.trans (map_zero _).symm)))
        apply mul_left_cancel₀ husF
        have h1 : algebraMap R (FractionRing R) s *
            algebraMap Rs (FractionRing R) (IsLocalization.mk' Rs c sPow) =
            algebraMap R (FractionRing R) c := by
          rw [IsScalarTower.algebraMap_apply R Rs (FractionRing R), ← map_mul]
          have hsp : algebraMap R Rs s * IsLocalization.mk' Rs c sPow =
              algebraMap R Rs c := IsLocalization.mk'_spec' Rs c sPow
          rw [hsp, ← IsScalarTower.algebraMap_apply R Rs (FractionRing R)]
        have h2 : algebraMap R (FractionRing R) u₀ *
            algebraMap (Localization.Away u₀) (FractionRing R) (TauCeti.Localization.divBy x u₀) =
            algebraMap R (FractionRing R) x := by
          rw [IsScalarTower.algebraMap_apply R (Localization.Away u₀) (FractionRing R),
            ← map_mul, TauCeti.Localization.algebraMap_mul_divBy,
            ← IsScalarTower.algebraMap_apply R (Localization.Away u₀) (FractionRing R)]
        calc (algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) u₀) *
              algebraMap Rs (FractionRing R) (IsLocalization.mk' Rs c sPow)
            = algebraMap R (FractionRing R) u₀ *
                (algebraMap R (FractionRing R) s *
                  algebraMap Rs (FractionRing R) (IsLocalization.mk' Rs c sPow)) := by ring
          _ = algebraMap R (FractionRing R) u₀ * algebraMap R (FractionRing R) c := by rw [h1]
          _ = algebraMap R (FractionRing R) (c * u₀) := by rw [map_mul, mul_comm]
          _ = algebraMap R (FractionRing R) (s * x) := by rw [hmul]
          _ = algebraMap R (FractionRing R) s *
                (algebraMap R (FractionRing R) u₀ *
                  algebraMap (Localization.Away u₀) (FractionRing R)
                    (TauCeti.Localization.divBy x u₀)) := by rw [h2, map_mul]
          _ = (algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) u₀) *
                algebraMap (Localization.Away u₀) (FractionRing R)
                  (TauCeti.Localization.divBy x u₀) := by ring
    have hspec : ∀ x : Bu, algebraMap Rs (FractionRing R) (hBu_in_Rs x.2).choose =
        algebraMap (Localization.Away u₀) (FractionRing R) x.1 :=
      fun x => (hBu_in_Rs x.2).choose_spec
    let toRs : Bu →+* Rs :=
      { toFun := fun x => (hBu_in_Rs x.2).choose
        map_one' := IsFractionRing.injective Rs (FractionRing R) (by
          rw [hspec 1, map_one]; exact map_one _)
        map_mul' := fun x y => IsFractionRing.injective Rs (FractionRing R) (by
          rw [map_mul, hspec (x * y), hspec x, hspec y, Subalgebra.coe_mul, map_mul])
        map_zero' := IsFractionRing.injective Rs (FractionRing R) (by
          rw [hspec 0, map_zero]; exact map_zero _)
        map_add' := fun x y => IsFractionRing.injective Rs (FractionRing R) (by
          rw [map_add, hspec (x + y), hspec x, hspec y, Subalgebra.coe_add, map_add]) }
    have htoRs_R : ∀ r : R, toRs (algebraMap R Bu r) = algebraMap R Rs r := fun r =>
      IsFractionRing.injective Rs (FractionRing R) (by
        rw [← IsScalarTower.algebraMap_apply R Rs (FractionRing R)]
        change algebraMap Rs (FractionRing R) (hBu_in_Rs (algebraMap R Bu r).2).choose = _
        rw [hspec (algebraMap R Bu r)]
        exact (IsScalarTower.algebraMap_apply R (Localization.Away u₀) (FractionRing R) r).symm)
    let : Algebra Bu Rs := toRs.toAlgebra
    have : IsScalarTower R Bu Rs := IsScalarTower.of_algebraMap_eq fun r => (htoRs_R r).symm
    have htoRs_inj : Function.Injective toRs := fun x y hxy => by
      apply Subtype.ext
      apply IsFractionRing.injective (Localization.Away u₀) (FractionRing R)
      rw [← hspec x, ← hspec y]
      exact congrArg (algebraMap Rs (FractionRing R)) hxy
    have hIsLoc : IsLocalization.Away (algebraMap R Bu s) Rs :=
      { map_units := fun t => by
          obtain ⟨n, hn⟩ := t.2
          dsimp only at hn
          change IsUnit (toRs t.1)
          rw [← hn, map_pow, htoRs_R]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Rs) s).pow n
        surj := fun z => by
          obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj (Submonoid.powers s) z
          obtain ⟨n, hn⟩ := t.2
          dsimp only at hn hrt
          refine ⟨⟨algebraMap R Bu r, ⟨algebraMap R Bu s ^ n, n, rfl⟩⟩, ?_⟩
          change z * toRs (algebraMap R Bu s ^ n) = toRs (algebraMap R Bu r)
          rw [map_pow, htoRs_R, htoRs_R, ← map_pow, hn]
          exact hrt
        exists_of_eq := fun {x y} hxy => ⟨1, by simp [htoRs_inj hxy]⟩ }
    let fB : Spec (.of Bu) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R Bu))
    have hpre : fB ⁻¹ᵁ Us = PrimeSpectrum.basicOpen (algebraMap R Bu s) := by
      change Spec.map (CommRingCat.ofHom (algebraMap R Bu)) ⁻¹ᵁ PrimeSpectrum.basicOpen s = _
      rw [SpecMap_preimage_basicOpen, CommRingCat.ofHom_apply]
    let eB : Localization.Away (algebraMap R Bu s) ≃ₐ[Bu] Rs :=
      IsLocalization.algEquiv (Submonoid.powers (algebraMap R Bu s)) _ Rs
    let eB_iso : CommRingCat.of Rs ≅ CommRingCat.of (Localization.Away (algebraMap R Bu s)) :=
      eB.toRingEquiv.symm.toCommRingCatIso
    let g : (fB ⁻¹ᵁ Us).toScheme ⟶ Us.toScheme :=
      ((Spec (.of Bu)).isoOfEq hpre).hom ≫
        (basicOpenIsoSpecAway (R := .of Bu) (algebraMap R Bu s)).hom ≫
        Spec.map eB_iso.hom ≫
        (basicOpenIsoSpecAway (R := .of R) s).inv
    have hg_iso : IsIso g := inferInstance
    have hfB_eq : fB ∣_ Us = g := by
      rw [← cancel_mono Us.ι, morphismRestrict_ι]
      simp only [g, Category.assoc]
      have hUs_ι : (basicOpenIsoSpecAway (R := .of R) s).inv ≫ Us.ι =
          Spec.map (CommRingCat.ofHom (algebraMap R Rs)) := by
        rw [← basicOpenIsoSpecAway_hom_SpecMap (R := .of R) s, Iso.inv_hom_id_assoc]
      rw [hUs_ι, ← Spec.map_comp]
      rw [← Scheme.isoOfEq_hom_ι (Spec (.of Bu)) hpre, Category.assoc,
        ← basicOpenIsoSpecAway_hom_SpecMap (R := .of Bu) (algebraMap R Bu s), Category.assoc,
        ← Spec.map_comp]
      congr 2
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext r
      change algebraMap Bu (Localization.Away (algebraMap R Bu s)) (algebraMap R Bu r) =
        eB.toRingEquiv.symm (algebraMap R Rs r)
      symm
      rw [RingEquiv.symm_apply_eq]
      exact ((eB.commutes (algebraMap R Bu r)).trans (htoRs_R r)).symm
    exact hfB_eq ▸ hg_iso
  -- 3. Since `R_s` is integrally closed and `π ∣_ Us` is iso, `ν` is iso over `π ⁻¹ᵁ Us`.
  have hνs : IsIso (ν ∣_ (π ⁻¹ᵁ Us)) := by
    let eSch : (π ⁻¹ᵁ Us).toScheme ≅ Spec (.of (Localization.Away s)) :=
      asIso (π ∣_ Us) ≪≫ basicOpenIsoSpecAway (R := .of R) s
    have haffY : IsAffineOpen (π ⁻¹ᵁ Us) :=
      IsAffine.of_isIso eSch.hom
    have : IsIntegrallyClosed (Localization.Away s) :=
      isIntegrallyClosed_of_isLocalization (M := Submonoid.powers s) (S := Localization.Away s) (by
        rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs))
    let eRing : CommRingCat.of (Localization.Away s) ≅ Γ(Y, π ⁻¹ᵁ Us) :=
      (Scheme.ΓSpecIso (.of (Localization.Away s))).symm ≪≫
        Scheme.Γ.mapIso eSch.op ≪≫ (π ⁻¹ᵁ Us).topIso
    have : IsIntegrallyClosed Γ(Y, π ⁻¹ᵁ Us) :=
      IsIntegrallyClosed.of_equiv eRing.commRingCatIsoToRingEquiv
    exact isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed haffY
  -- 4. Combine `ν ∣_ (π ⁻¹ᵁ Us)` and `π ∣_ Us`.
  have hgoal : IsIso ((ν ≫ π) ∣_ Us) := by
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hνs hπs
  have hπ_goal : (ν ≫ Proj.toSpecCoeff (reesAlgebra.grade I)) = (ν ≫ π) := by
    rw [hπ_eq]
  have h' : IsIso ((ν ≫ Proj.toSpecCoeff (reesAlgebra.grade I)) ∣_ Us) := hπ_goal.symm ▸ hgoal
  exact h'

/-- The normalized blowup of a two-generated ideal in a Noetherian normal domain
is an isomorphism on a basic neighborhood of each height-one prime. -/
private lemma blowup_normalization_isIso_basicOpen_of_coheight_eq_one
    (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (a₀ b₀ : R) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (p : Spec (.of R)) (hp : Order.coheight p = 1) :
    letI : AlgebraicGeometry.IsIntegral (Proj (reesAlgebra.grade (Ideal.span ({a₀, b₀} : Set R)))) :=
      blowup_isIntegral R a₀ b₀ ha₀ hb₀
    let I : Ideal R := Ideal.span ({a₀, b₀} : Set R)
    let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
    let ρ : (Y.fromSpecStalk (genericPoint Y)).normalization ⟶ Spec (.of R) :=
      (Y.fromSpecStalk (genericPoint Y)).fromNormalization ≫ Proj.toSpecCoeff (reesAlgebra.grade I)
    ∃ s : R, s ∉ p.asIdeal ∧ IsIso (ρ ∣_ (PrimeSpectrum.basicOpen s : (Spec (.of R)).Opens)) := by
  let S : Scheme.{u} := Spec (.of R)
  have : p.asIdeal.IsPrime := p.isPrime
  let : Algebra R ((structurePresheafInCommRingCat R).stalk p) :=
    (StructureSheaf.toStalk R p).hom.toAlgebra
  let eSp : S.presheaf.stalk p ≃+* Localization.AtPrime p.asIdeal :=
    (StructureSheaf.stalkIso R p).toRingEquiv.symm
  have hp_ht : p.asIdeal.height = 1 := by
    have hdim := ringKrullDim_stalk_eq_coheight (X := S) p
    rw [hp, ringKrullDim_eq_of_ringEquiv eSp,
      IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal] at hdim
    exact_mod_cast hdim
  let A := Localization.AtPrime p.asIdeal
  have : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp_ht _
  have hdiv : algebraMap R A a₀ ∣ algebraMap R A b₀ ∨
      algebraMap R A b₀ ∣ algebraMap R A a₀ := by
    simpa only [IsDiscreteValuationRing.addVal_le_iff_dvd] using
      le_total (IsDiscreteValuationRing.addVal A (algebraMap R A a₀))
        (IsDiscreteValuationRing.addVal A (algebraMap R A b₀))
  have hclear (u v : R) (h : algebraMap R A u ∣ algebraMap R A v) :
      ∃ s c : R, s ∉ p.asIdeal ∧ s * v = c * u := by
    obtain ⟨w, hw⟩ := h
    obtain ⟨⟨c, ⟨s, hs⟩⟩, hcs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl w
    have hsw : algebraMap R A s * w = algebraMap R A c := by
      rw [← hcs]
      exact IsLocalization.mk'_spec' A c ⟨s, hs⟩
    refine ⟨s, c, hs, IsLocalization.injective A p.asIdeal.primeCompl_le_nonZeroDivisors ?_⟩
    rw [map_mul, map_mul, hw, ← hsw]
    ring
  rcases hdiv with hab | hba
  · obtain ⟨s, c, hs, hmul⟩ := hclear a₀ b₀ hab
    exact ⟨s, hs, blowup_normalization_isIso_basicOpen R a₀ b₀ ha₀ hb₀ a₀ b₀ ha₀ hb₀
      rfl s c (fun h => hs (h ▸ p.asIdeal.zero_mem)) hmul⟩
  · obtain ⟨s, c, hs, hmul⟩ := hclear b₀ a₀ hba
    exact ⟨s, hs, blowup_normalization_isIso_basicOpen R a₀ b₀ ha₀ hb₀ b₀ a₀ hb₀ ha₀
      (by rw [Set.pair_comm]) s c (fun h => hs (h ▸ p.asIdeal.zero_mem)) hmul⟩

set_option maxHeartbeats 400000 in
/-- **Chart lemma for Way 1:** on the normalized blowup `ρ : Yn ⟶ Spec R` of `Spec R` along
`I = (a₀, b₀)`, at any codimension-two point `z' ∈ Yn` lying over `q` in the chart `D₊(u₀)`
where `(u₀, v₀)` is `(a₀, b₀)` or `(b₀, a₀)`, there is a finite-type integrally closed `K`-domain
`R'` with a maximal ideal `q'` of height two, a ring isomorphism `Yn.presheaf.stalk z' ≃+* R'_{q'}`,
and nonzero elements `u', h' ∈ R'` representing `u₀` and `v₀/u₀` such that
`commonOrderMeasure R'_{q'} u' h' < commonOrderMeasure R_q a₀ b₀`. -/
private lemma blowup_chart_measure_lt (K : Type u) [Field K]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    [IsIntegrallyClosed R] (q : Ideal R) [q.IsMaximal] (hq : q.height = 2)
    (a₀ b₀ : R) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (u₀ v₀ : R) (hpair : (u₀ = a₀ ∧ v₀ = b₀) ∨ (u₀ = b₀ ∧ v₀ = a₀))
    (hm_pos :
      haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
      haveI : IsNoetherianRing (Localization.AtPrime q) := inferInstance
      haveI : IsIntegrallyClosed (Localization.AtPrime q) :=
        isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
          q.primeCompl_le_nonZeroDivisors
      haveI : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
        rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
      0 < commonOrderMeasure (Localization.AtPrime q)
            (algebraMap R (Localization.AtPrime q) a₀)
            (algebraMap R (Localization.AtPrime q) b₀)) :
    letI : AlgebraicGeometry.IsIntegral (Proj (reesAlgebra.grade (Ideal.span ({a₀, b₀} : Set R)))) :=
      blowup_isIntegral R a₀ b₀ ha₀ hb₀
    let I : Ideal R := Ideal.span ({a₀, b₀} : Set R)
    let S : Scheme.{u} := Spec (.of R)
    let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
    let π : Y ⟶ S := Proj.toSpecCoeff (reesAlgebra.grade I)
    let Yn : Scheme.{u} := (Y.fromSpecStalk (genericPoint Y)).normalization
    let ν : Yn ⟶ Y := (Y.fromSpecStalk (genericPoint Y)).fromNormalization
    let ρ : Yn ⟶ S := ν ≫ π
    have hu₀I : u₀ ∈ I := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Ideal.subset_span (by simp)
    ∀ (z' : Yn), ρ z' = ⟨q, inferInstance⟩ → Order.coheight z' = 2 →
      ν z' ∈ (affineBlowupι (Localization.Away u₀) hu₀I).opensRange →
      ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : Algebra K R')
        (_ : Algebra.FiniteType K R') (_ : IsIntegrallyClosed R')
        (q' : Ideal R') (_ : q'.IsMaximal) (hq' : q'.height = 2)
        (u' h' : R') (_ : u' ≠ 0) (_ : h' ≠ 0)
        (eZ : Yn.presheaf.stalk z' ≃+* Localization.AtPrime q'),
        (haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
         haveI : IsNoetherianRing (Localization.AtPrime q) := inferInstance
         haveI : IsIntegrallyClosed (Localization.AtPrime q) :=
           isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
             q.primeCompl_le_nonZeroDivisors
         haveI : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
           rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
         haveI : IsNoetherianRing R' := Algebra.FiniteType.isNoetherianRing K R'
         haveI : IsNoetherianRing (Localization.AtPrime q') := inferInstance
         haveI : IsIntegrallyClosed (Localization.AtPrime q') :=
           isIntegrallyClosed_of_isLocalization (M := q'.primeCompl) (S := Localization.AtPrime q')
             q'.primeCompl_le_nonZeroDivisors
         haveI : Ring.KrullDimLE 2 (Localization.AtPrime q') := by
           rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q', hq']; rfl
         commonOrderMeasure (Localization.AtPrime q')
             (algebraMap R' (Localization.AtPrime q') u')
             (algebraMap R' (Localization.AtPrime q') h') <
           commonOrderMeasure (Localization.AtPrime q)
             (algebraMap R (Localization.AtPrime q) a₀)
             (algebraMap R (Localization.AtPrime q) b₀)) ∧
        eZ (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv u₀))) =
          algebraMap R' (Localization.AtPrime q') u' ∧
        eZ (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv v₀))) =
          algebraMap R' (Localization.AtPrime q') (u' * h') := by
  classical
  dsimp only
  intro z' hz'ρ hz'_coh hz'_u
  let : AlgebraicGeometry.IsIntegral (Proj (reesAlgebra.grade (Ideal.span ({a₀, b₀} : Set R)))) :=
    blowup_isIntegral R a₀ b₀ ha₀ hb₀
  let I : Ideal R := Ideal.span ({a₀, b₀} : Set R)
  let S : Scheme.{u} := Spec (.of R)
  let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
  let π : Y ⟶ S := Proj.toSpecCoeff (reesAlgebra.grade I)
  let Yn : Scheme.{u} := (Y.fromSpecStalk (genericPoint Y)).normalization
  let ν : Yn ⟶ Y := (Y.fromSpecStalk (genericPoint Y)).fromNormalization
  let ρ : Yn ⟶ S := ν ≫ π
  have hu₀ : u₀ ≠ 0 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hv₀ : v₀ ≠ 0 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hI_eq : Ideal.span ({u₀, v₀} : Set R) = I := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Set.pair_comm]
  have hu₀I : u₀ ∈ I := hI_eq ▸ Ideal.subset_span (by simp)
  have hv₀I : v₀ ∈ I := hI_eq ▸ Ideal.subset_span (by simp)
  -- Set up scheme instances on `S`, `Y`, `Yn`.
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
      q.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
  let : S.Over (Spec (.of K)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
  have : LocallyOfFiniteType (S ↘ Spec (.of K)) :=
    HasRingHomProperty.Spec_iff.mpr (by
      change (algebraMap K R).FiniteType
      exact RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType K R›)
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  have : IsNormalScheme S := isNormalScheme_Spec (.of R)
  have hI_fg : I.FG := ⟨{a₀, b₀}, by simp [I]⟩
  have : IsProper π := by
    change IsProper (Proj.toSpecCoeff (reesAlgebra.grade I))
    rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra]
    exact isProper_toSpecZero_reesAlgebra (I := I) hI_fg
  let : Y.Over (Spec (.of K)) := ⟨π ≫ S ↘ Spec (.of K)⟩
  have : π.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (π ≫ S ↘ Spec (.of K)))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have : IsAffineHom (Y.fromSpecStalk (genericPoint Y)) := isAffineHom_fromSpecStalk_genericPoint Y
  have : IsLocallyNoetherian (Spec (Y.presheaf.stalk (genericPoint Y))) := inferInstance
  have : IsNormalScheme (Spec (Y.presheaf.stalk (genericPoint Y))) :=
    isNormalScheme_Spec (Y.presheaf.stalk (genericPoint Y))
  have : IsNormalScheme Yn :=
    Scheme.Hom.isNormalScheme_normalization (Y.fromSpecStalk (genericPoint Y))
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (Y ↘ Spec (.of K))
  have : IsModification ν := inferInstance
  have : IsDominant ν := inferInstance
  let : Yn.Over (Spec (.of K)) := ⟨ρ ≫ S ↘ Spec (.of K)⟩
  have : ρ.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Yn ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (ρ ≫ S ↘ Spec (.of K)))
  have : IsLocallyNoetherian Yn := LocallyOfFiniteType.isLocallyNoetherian (Yn ↘ Spec (.of K))
  have hiso_codim1 : ∀ p : S, Order.coheight p = 1 →
      ∃ s : R, s ∉ p.asIdeal ∧ IsIso (ρ ∣_ (PrimeSpectrum.basicOpen s : S.Opens)) :=
    blowup_normalization_isIso_basicOpen_of_coheight_eq_one R a₀ b₀ ha₀ hb₀
  have hiso_ab : IsIso (ρ ∣_ (PrimeSpectrum.basicOpen (a₀ * b₀) : S.Opens)) := by
    exact blowup_normalization_isIso_basicOpen R a₀ b₀ ha₀ hb₀ a₀ b₀ ha₀ hb₀ rfl
      (a₀ * b₀) (b₀ * b₀) (mul_ne_zero ha₀ hb₀) (by ring)
  -- Affine open chart `V = ν⁻¹(D₊(u₀))` of `Yn` containing `z'`.
  have : IsDomain (Localization.Away u₀) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers u₀) _ (by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hu₀))
  let Bu := I.affineBlowup u₀ (Localization.Away u₀)
  let ιu : Spec (.of Bu) ⟶ Y := affineBlowupι (Localization.Away u₀) hu₀I
  let V : Yn.Opens := ν ⁻¹ᵁ ιu.opensRange
  have hz'V : z' ∈ V := hz'_u
  have : Nonempty V := ⟨⟨z', hz'V⟩⟩
  have hV : IsAffineOpen V := (isAffineOpen_opensRange ιu).preimage ν
  let R' : Type u := Γ(Yn, V)
  have : IsDomain R' := IsIntegral.component_integral (X := Yn) V
  have : IsNormalScheme (Spec (.of R')) := IsNormalScheme.of_isOpenImmersion hV.fromSpec
  have : IsIntegrallyClosed R' := (isNormalScheme_Spec_iff (.of R')).mp inferInstance
  have hLT_V : LocallyOfFiniteType (hV.fromSpec ≫ Yn ↘ Spec (.of K)) := inferInstance
  obtain ⟨φK, hφK⟩ := Spec.map_surjective (hV.fromSpec ≫ Yn ↘ Spec (.of K))
  let : Algebra K R' := φK.hom.toAlgebra
  have : Algebra.FiniteType K R' := by
    have hFT : φK.hom.FiniteType := HasRingHomProperty.Spec_iff.mp (hφK ▸ hLT_V)
    simpa [RingHom.FiniteType] using hFT
  have : IsNoetherianRing R' := Algebra.FiniteType.isNoetherianRing K R'
  -- Prime `q'` of `z'` in `R'`, maximal of height 2.
  let q' : Ideal R' := (hV.primeIdealOf ⟨z', hz'V⟩).asIdeal
  have : q'.IsPrime := (hV.primeIdealOf ⟨z', hz'V⟩).isPrime
  let : Algebra R' (Yn.presheaf.stalk z') := (Yn.presheaf.germ V z' hz'V).hom.toAlgebra
  have hloc_z' : IsLocalization.AtPrime (Yn.presheaf.stalk z') q' :=
    hV.isLocalization_stalk ⟨z', hz'V⟩
  let eZ : Yn.presheaf.stalk z' ≃+* Localization.AtPrime q' :=
    (IsLocalization.algEquiv q'.primeCompl (Yn.presheaf.stalk z') (Localization.AtPrime q')).toRingEquiv
  have hq' : q'.height = 2 := by
    have hdim := ringKrullDim_stalk_eq_coheight (X := Yn) z'
    rw [hz'_coh, ringKrullDim_eq_of_ringEquiv eZ, IsLocalization.AtPrime.ringKrullDim_eq_height q'] at hdim
    exact_mod_cast hdim
  have hdimS : topologicalKrullDim S = 2 := by
    let z_q : S := ⟨q, inferInstance⟩
    let : Algebra R ((structurePresheafInCommRingCat R).stalk z_q) :=
      (StructureSheaf.toStalk R z_q).hom.toAlgebra
    let eSpecA : S.presheaf.stalk z_q ≃+* Localization.AtPrime q :=
      (StructureSheaf.stalkIso R z_q).toRingEquiv.symm
    have hz_q_coh : Order.coheight z_q = 2 := by
      have hdim := ringKrullDim_stalk_eq_coheight (X := S) z_q
      rw [ringKrullDim_eq_of_ringEquiv eSpecA,
        IsLocalization.AtPrime.ringKrullDim_eq_height q, hq] at hdim
      exact_mod_cast hdim.symm
    have hz_q_ht : Order.height z_q = 0 := by
      rw [Order.height_eq_zero]
      intro w hw
      have hle : q ≤ w.asIdeal := (PrimeSpectrum.le_iff_specializes z_q w).mpr hw
      exact le_of_eq (PrimeSpectrum.ext (‹q.IsMaximal›.eq_of_le w.isPrime.ne_top hle))
    have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K z_q
    rw [hz_q_coh, hz_q_ht] at h
    simpa using h.symm
  have hdimYn : topologicalKrullDim Yn = 2 := by
    let Uab : S.Opens := PrimeSpectrum.basicOpen (a₀ * b₀)
    have hUab_ne : Nonempty Uab :=
      ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => mul_ne_zero ha₀ hb₀ (Ideal.mem_bot.mp h)⟩⟩
    have hpre_ne : Nonempty (ρ ⁻¹ᵁ Uab) := ⟨(asIso (ρ ∣_ Uab)).inv hUab_ne.some⟩
    have h1 := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (Yn ↘ Spec (.of K)) (ρ ⁻¹ᵁ Uab).ι.isOpenEmbedding
    have h2 := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (S ↘ Spec (.of K)) Uab.ι.isOpenEmbedding
    have h3 : topologicalKrullDim (ρ ⁻¹ᵁ Uab) = topologicalKrullDim Uab :=
      (asIso (ρ ∣_ Uab)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    rw [← h1, h3, h2, hdimS]
  have hq'_max : q'.IsMaximal := by
    have hz'_ht : Order.height z' = 0 := by
      have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K z'
      rw [hz'_coh, hdimYn] at h
      exact enat_eq_sub_of_add_eq_withBot (k := 2) (m := 2) h
    have hz'_closed : IsClosed ({z'} : Set Yn) := by
      have hcl : closure ({z'} : Set Yn) = {z'} := by
        ext x; constructor
        · intro hx
          have hsp : z' ⤳ x := specializes_iff_mem_closure.mpr hx
          have hsp' : x ⤳ z' := (Order.height_eq_zero.mp hz'_ht) hsp
          exact Set.mem_singleton_iff.mpr (hsp'.antisymm hsp).eq
        · exact fun hx => subset_closure hx
      rw [← hcl]; exact isClosed_closure
    have hp_closed : IsClosed ({hV.primeIdealOf ⟨z', hz'V⟩} : Set (PrimeSpectrum R')) := by
      have hpre := hz'_closed.preimage hV.fromSpec.continuous
      have heq : hV.fromSpec ⁻¹' {z'} = {hV.primeIdealOf ⟨z', hz'V⟩} := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hp
          exact hV.fromSpec.isOpenEmbedding.injective (hp.trans (hV.fromSpec_primeIdealOf ⟨z', hz'V⟩).symm)
        · rintro rfl; exact hV.fromSpec_primeIdealOf ⟨z', hz'V⟩
      rwa [heq] at hpre
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hp_closed
  -- Finite dominant ring map `φ_B : Bu →+* R'` from `ν ∣_ ιu.opensRange`.
  let g_B : Spec (.of R') ⟶ Spec (.of Bu) :=
    hV.isoSpec.inv ≫ (ν ∣_ ιu.opensRange) ≫ ιu.isoOpensRange.inv
  let φ_B : Bu →+* R' := (Spec.preimage g_B).hom
  have hgB_eq : Spec.map (CommRingCat.ofHom φ_B) = g_B := Spec.map_preimage g_B
  have hgB_fin : IsFinite g_B := inferInstance
  have hφB_fin : φ_B.Finite := (IsFinite.SpecMap_iff _).mp (hgB_eq.symm ▸ hgB_fin)
  let : Algebra Bu R' := φ_B.toAlgebra
  have : Module.Finite Bu R' := hφB_fin
  have : Algebra.IsIntegral Bu R' := Algebra.IsIntegral.of_finite Bu R'
  have hgB_dom : IsDominant g_B := by
    have hdense : Dense (ιu.opensRange : Set Y) :=
      ιu.opensRange.isOpen.dense ⟨ν z', hz'_u⟩
    have : IsDominant (ν ∣_ ιu.opensRange) := (isDominant_morphismRestrict_iff ν hdense).mpr inferInstance
    infer_instance
  have hgen_bot : ∀ (D : Type u) [CommRing D] [IsDomain D],
      genericPoint (Spec (.of D)) = ⟨⊥, Ideal.isPrime_bot⟩ := fun D _ _ =>
    PrimeSpectrum.ext (le_antisymm
      ((PrimeSpectrum.le_iff_specializes _ _).mpr
        (genericPoint_specializes (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D)))
      bot_le)
  have hφB_inj : Function.Injective φ_B := by
    have hgen : g_B (genericPoint (Spec (.of R'))) = genericPoint (Spec (.of Bu)) :=
      g_B.genericPoint_eq_of_isDominant
    rw [hgen_bot R', hgen_bot Bu, ← hgB_eq] at hgen
    have hker : RingHom.ker φ_B = ⊥ := by
      have h1 : Ideal.comap φ_B ⊥ = ⊥ := congrArg PrimeSpectrum.asIdeal hgen
      ext x
      change φ_B x = 0 ↔ x = 0
      rw [← Ideal.mem_bot (R := R'), ← Ideal.mem_bot (R := Bu), ← h1]
      rfl
    exact (RingHom.injective_iff_ker_eq_bot φ_B).mpr hker
  -- Compatibility of `φ_B ∘ algebraMap R Bu` with `ρ`.
  have hcomp_ρ : Spec.map (CommRingCat.ofHom (φ_B.comp (algebraMap R Bu))) = hV.fromSpec ≫ ρ := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hgB_eq]
    simp only [g_B, ρ, π, TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra, Category.assoc]
    rw [← affineBlowupι_toSpecZero (Localization.Away u₀) hu₀I,
      Scheme.Hom.isoOpensRange_inv_comp_assoc, morphismRestrict_ι_assoc,
      IsAffineOpen.isoSpec_inv_ι_assoc]
  have hρ_appLE : CommRingCat.ofHom (φ_B.comp (algebraMap R Bu)) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ ρ.appLE ⊤ V le_top := by
    apply Spec.map_injective
    rw [hcomp_ρ, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top (X := S)]
    exact ((isAffineOpen_top S).SpecMap_appLE_fromSpec ρ hV le_top).symm
  -- Elements `u'`, `h'` in `R'`.
  let h_B : Bu := ⟨TauCeti.Localization.divBy v₀ u₀, Ideal.divBy_mem_affineBlowup hv₀I⟩
  let u' : R' := φ_B (algebraMap R Bu u₀)
  let h' : R' := φ_B h_B
  have hpow_u : Submonoid.powers u₀ ≤ nonZeroDivisors R := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hu₀)
  have hu'_ne0 : u' ≠ 0 := fun h0 => by
    have h1 : algebraMap R Bu u₀ = 0 := hφB_inj (h0.trans (map_zero _).symm)
    have h2 : algebraMap R (Localization.Away u₀) u₀ = 0 := congrArg Subtype.val h1
    exact hu₀ (IsLocalization.injective (M := Submonoid.powers u₀) (Localization.Away u₀) hpow_u
      (h2.trans (map_zero _).symm))
  have hmul_Bu : algebraMap R Bu u₀ * h_B = algebraMap R Bu v₀ := by
    apply Subtype.ext
    exact TauCeti.Localization.algebraMap_mul_divBy v₀ u₀
  have hmul_R' : u' * h' = φ_B (algebraMap R Bu v₀) := by
    dsimp only [u', h']
    rw [← map_mul, hmul_Bu]
  have hh'_ne0 : h' ≠ 0 := fun h0 => by
    have hv'0 : φ_B (algebraMap R Bu v₀) = 0 := by rw [← hmul_R', h0, mul_zero]
    have h1 : algebraMap R Bu v₀ = 0 := hφB_inj (hv'0.trans (map_zero _).symm)
    have h2 : algebraMap R (Localization.Away u₀) v₀ = 0 := congrArg Subtype.val h1
    exact hv₀ (IsLocalization.injective (M := Submonoid.powers u₀) (Localization.Away u₀) hpow_u
      (h2.trans (map_zero _).symm))
  have heZ_eval : ∀ r : R,
      eZ (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) =
        algebraMap R' (Localization.AtPrime q') (φ_B (algebraMap R Bu r)) := fun r => by
    have h1 : Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
        Yn.presheaf.germ V z' hz'V (ρ.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv r)) := by
      change _ = Yn.presheaf.germ V z' hz'V (Yn.presheaf.map (homOfLE le_top).op
        (ρ.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)))
      exact (Yn.presheaf.germ_res_apply (homOfLE le_top) z' hz'V _).symm
    have h2 : ρ.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv r) = φ_B (algebraMap R Bu r) := by
      have := congrArg (fun f => f.hom r) hρ_appLE
      exact this.symm
    rw [h1, h2]
    exact AlgEquiv.commutes
      (IsLocalization.algEquiv q'.primeCompl (Yn.presheaf.stalk z') (Localization.AtPrime q')) _
  have : IsIntegrallyClosed (Localization.AtPrime q') :=
    isIntegrallyClosed_of_isLocalization (M := q'.primeCompl) (S := Localization.AtPrime q')
      q'.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 2 (Localization.AtPrime q') := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q', hq']; rfl
  -- Strict decrease of `commonOrderMeasure`!
  have hlt_measure :
      commonOrderMeasure (Localization.AtPrime q')
          (algebraMap R' (Localization.AtPrime q') u')
          (algebraMap R' (Localization.AtPrime q') h') <
        commonOrderMeasure (Localization.AtPrime q)
          (algebraMap R (Localization.AtPrime q) a₀)
          (algebraMap R (Localization.AtPrime q) b₀) := by
    let A := Localization.AtPrime q
    let A' := Localization.AtPrime q'
    have hsymm_ab : commonOrderMeasure A (algebraMap R A u₀) (algebraMap R A v₀) =
        commonOrderMeasure A (algebraMap R A a₀) (algebraMap R A b₀) := by
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
      · rw [hu, hv]
        unfold commonOrderMeasure
        refine finsum_congr fun p => ?_
        split_ifs with h1 h2 h2
        · exact add_comm _ _
        · exact absurd ⟨h1.2, h1.1⟩ h2
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · rfl
    rw [← hsymm_ab]
    -- Abbreviate the summands on `A'` and `A`.
    let termA' : {P : Ideal A' // P.IsPrime ∧ P.height = 1} → ℕ := fun P =>
      haveI : P.1.IsPrime := P.2.1
      haveI : IsDiscreteValuationRing (Localization.AtPrime P.1) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one P.2.2 _
      if algebraMap R' A' u' ∈ P.1 ∧ algebraMap R' A' h' ∈ P.1 then
        (Ring.ord (Localization.AtPrime P.1) (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' u'))).toNat +
        (Ring.ord (Localization.AtPrime P.1) (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' h'))).toNat
      else 0
    let termA : {P : Ideal A // P.IsPrime ∧ P.height = 1} → ℕ := fun P =>
      haveI : P.1.IsPrime := P.2.1
      haveI : IsDiscreteValuationRing (Localization.AtPrime P.1) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one P.2.2 _
      if algebraMap R A u₀ ∈ P.1 ∧ algebraMap R A v₀ ∈ P.1 then
        (Ring.ord (Localization.AtPrime P.1) (algebraMap A (Localization.AtPrime P.1) (algebraMap R A u₀))).toNat +
        (Ring.ord (Localization.AtPrime P.1) (algebraMap A (Localization.AtPrime P.1) (algebraMap R A v₀))).toNat
      else 0
    change ∑ᶠ P, termA' P < ∑ᶠ P, termA P
    have hu'A'_ne0 : algebraMap R' A' u' ≠ 0 := fun h0 =>
      hu'_ne0 (IsLocalization.injective A' q'.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
    have hu₀A_ne0 : algebraMap R A u₀ ≠ 0 := fun h0 =>
      hu₀ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
    have hfinA' : (Function.support termA').Finite :=
      commonOrderMeasure_hasFiniteSupport A' hu'A'_ne0 (algebraMap R' A' h')
    have hfinA : (Function.support termA).Finite :=
      commonOrderMeasure_hasFiniteSupport A hu₀A_ne0 (algebraMap R A v₀)
    by_cases hsupp_empty : hfinA'.toFinset = ∅
    · have h0 : ∑ᶠ P, termA' P = 0 := by
        rw [finsum_eq_sum _ hfinA']
        simp [hsupp_empty]
      rw [h0]
      change 0 < commonOrderMeasure A (algebraMap R A u₀) (algebraMap R A v₀)
      exact hsymm_ab.symm ▸ hm_pos
    -- Every `P ∈ hfinA'.toFinset` maps injectively to a `Q ∈ hfinA.toFinset` with `termA' P < termA Q`.
    have hstep : ∀ P : {P : Ideal A' // P.IsPrime ∧ P.height = 1}, termA' P ≠ 0 →
        ∃ Q : {Q : Ideal A // Q.IsPrime ∧ Q.height = 1},
          (∃ w : Yn, ∃ hw : w ∈ V,
            hV.primeIdealOf ⟨w, hw⟩ = ⟨P.1.comap (algebraMap R' A'), P.2.1.comap _⟩ ∧
            ρ w = ⟨Q.1.comap (algebraMap R A), Q.2.1.comap _⟩) ∧
          termA' P < termA Q := by
      intro P hPne
      have : P.1.IsPrime := P.2.1
      have hP_both : algebraMap R' A' u' ∈ P.1 ∧ algebraMap R' A' h' ∈ P.1 := by
        by_contra hnot
        exact hPne (by dsimp only [termA']; simp [hnot])
      let P_R' : Ideal R' := P.1.comap (algebraMap R' A')
      have : P_R'.IsPrime := inferInstance
      have hPR'_le : P_R' ≤ q' := by
        intro x hx
        by_contra hx'
        exact P.2.1.ne_top (Ideal.eq_top_of_isUnit_mem P.1 hx
          (IsLocalization.map_units A' (⟨x, hx'⟩ : q'.primeCompl)))
      have hPR'_lt : P_R' < q' := by
        refine lt_of_le_of_ne hPR'_le fun heq => ?_
        have hPmax : P.1 = IsLocalRing.maximalIdeal A' := by
          have h1 : Ideal.map (algebraMap R' A') P_R' = Ideal.map (algebraMap R' A') q' :=
            congrArg _ heq
          rw [IsLocalization.map_under q'.primeCompl _ P.1,
            IsLocalization.AtPrime.map_eq_maximalIdeal q' A'] at h1
          exact h1
        let hP_iso : Localization.AtPrime P.1 ≃+* A' :=
          (IsLocalization.atUnits A' P.1.primeCompl fun s hs => by
            have hs' : s ∉ IsLocalRing.maximalIdeal A' := hPmax ▸ hs
            exact not_not.mp hs').toRingEquiv.symm
        have hht2 : P.1.height = 2 := by
          have hdim := ringKrullDim_eq_of_ringEquiv hP_iso
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height P.1,
            IsLocalization.AtPrime.ringKrullDim_eq_height q', hq'] at hdim
          exact_mod_cast hdim
        rw [P.2.2] at hht2
        exact absurd hht2 (by decide)
      have hu'_P : u' ∈ P_R' := hP_both.1
      have hh'_P : h' ∈ P_R' := hP_both.2
      -- Point `w ∈ V` corresponding to `P_R'`.
      let w : Yn := hV.fromSpec ⟨P_R', inferInstance⟩
      have hwV : w ∈ V := by
        change w ∈ (V : Set Yn)
        rw [← hV.range_fromSpec]
        exact ⟨_, rfl⟩
      have hw_prime : hV.primeIdealOf ⟨w, hwV⟩ = ⟨P_R', inferInstance⟩ :=
        hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨w, hwV⟩)
      have hwz' : w ⤳ z' := by
        have hsp_spec : (⟨P_R', inferInstance⟩ : PrimeSpectrum R') ⤳ hV.primeIdealOf ⟨z', hz'V⟩ :=
          (PrimeSpectrum.le_iff_specializes _ _).mp hPR'_le
        simpa [w, hV.fromSpec_primeIdealOf] using hsp_spec.map hV.fromSpec.continuous
      -- Compute `ρ w` in `Spec R`.
      have hρw_asIdeal : (ρ w).asIdeal = P_R'.comap (φ_B.comp (algebraMap R Bu)) := by
        change ((hV.fromSpec ≫ ρ) ⟨P_R', inferInstance⟩).asIdeal = _
        rw [← hcomp_ρ]
        rfl
      have hρw_ne_zq : ρ w ≠ ⟨q, inferInstance⟩ := by
        intro hEq
        have hcomap_q : (P_R'.comap φ_B).comap (algebraMap R Bu) = q := by
          simpa [Ideal.comap_comap] using hρw_asIdeal.symm.trans (congrArg PrimeSpectrum.asIdeal hEq)
        let p_w : Ideal Bu := P_R'.comap φ_B
        have : p_w.IsPrime := inferInstance
        have hhB_pw : h_B ∈ p_w := hh'_P
        -- `R → Bu → Bu ⧸ p_w` is surjective because `Bu = R[1, h_B]` and `h_B ∈ p_w`.
        have hsurj : Function.Surjective
            ((Ideal.Quotient.mk p_w).comp (algebraMap R Bu)) := by
          intro y
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hx_mem : x.1 ∈ Algebra.adjoin R ((fun t : R => (TauCeti.Localization.divBy t u₀ : Localization.Away u₀)) '' ({u₀, v₀} : Set R)) := by
            rw [← Ideal.affineBlowup_eq_adjoin_of_span_eq hI_eq]
            exact x.2
          have hsub_gen : ∀ z ∈ Algebra.adjoin R ((fun t : R => (TauCeti.Localization.divBy t u₀ : Localization.Away u₀)) '' ({u₀, v₀} : Set R)),
              ∃ hz : z ∈ Bu, ∃ r : R, Ideal.Quotient.mk p_w ⟨z, hz⟩ =
                Ideal.Quotient.mk p_w (algebraMap R Bu r) := by
            intro z hz
            induction hz using Algebra.adjoin_induction with
            | mem t ht =>
              obtain ⟨s, hs, rfl⟩ := ht
              rcases hs with hsu | hsv
              · subst hsu
                have h1 : (TauCeti.Localization.divBy s s : Localization.Away s) = 1 := by
                  have hu_unit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
                  apply hu_unit.mul_left_cancel
                  rw [TauCeti.Localization.algebraMap_mul_divBy, mul_one]
                refine ⟨by dsimp only; rw [h1]; exact one_mem Bu, 1, ?_⟩
                congr 1; apply Subtype.ext
                rw [map_one]; exact h1
              · subst hsv
                refine ⟨Ideal.divBy_mem_affineBlowup hv₀I, 0, ?_⟩
                rw [RingHom.map_zero, RingHom.map_zero]
                exact Ideal.Quotient.eq_zero_iff_mem.mpr hhB_pw
            | algebraMap r =>
              exact ⟨Subalgebra.algebraMap_mem Bu r, r, rfl⟩
            | add x₁ x₂ _ _ ih₁ ih₂ =>
              obtain ⟨h1, r₁, hr₁⟩ := ih₁
              obtain ⟨h2, r₂, hr₂⟩ := ih₂
              refine ⟨add_mem h1 h2, r₁ + r₂, ?_⟩
              change Ideal.Quotient.mk p_w (⟨x₁, h1⟩ + ⟨x₂, h2⟩) = _
              rw [RingHom.map_add, hr₁, hr₂, ← RingHom.map_add, ← RingHom.map_add]
            | mul x₁ x₂ _ _ ih₁ ih₂ =>
              obtain ⟨h1, r₁, hr₁⟩ := ih₁
              obtain ⟨h2, r₂, hr₂⟩ := ih₂
              refine ⟨mul_mem h1 h2, r₁ * r₂, ?_⟩
              change Ideal.Quotient.mk p_w (⟨x₁, h1⟩ * ⟨x₂, h2⟩) = _
              rw [RingHom.map_mul, hr₁, hr₂, ← RingHom.map_mul, ← RingHom.map_mul]
          obtain ⟨_, r, hr⟩ := hsub_gen x.1 hx_mem
          exact ⟨r, hr.symm⟩
        have hker_R : RingHom.ker ((Ideal.Quotient.mk p_w).comp (algebraMap R Bu)) = q := by
          ext r
          simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          rw [← hcomap_q]; rfl
        let eF : (R ⧸ q) ≃+* (Bu ⧸ p_w) :=
          (Ideal.quotEquivOfEq hker_R.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
        have hF_pw : IsField (Bu ⧸ p_w) :=
          MulEquiv.isField (Ideal.Quotient.field q).toIsField eF.symm.toMulEquiv
        have hPR'_max : P_R'.IsMaximal :=
          isMaximal_of_finite_quotient_isField φ_B (RingHom.IsIntegral.of_finite hφB_fin) hF_pw
        exact hPR'_lt.ne (hPR'_max.eq_of_le ‹q'.IsMaximal›.ne_top hPR'_le)
      -- Also `ρ w ≠ ⊥` (since `u₀ ∈ (ρ w).asIdeal` and `u₀ ≠ 0`).
      have : (ρ w).asIdeal.IsPrime := (ρ w).isPrime
      have hu₀_ρw : u₀ ∈ (ρ w).asIdeal := by
        rw [hρw_asIdeal]; exact hu'_P
      have hρw_ne_bot : (ρ w).asIdeal ≠ ⊥ := fun h0 =>
        hu₀ (Ideal.mem_bot.mp (h0 ▸ hu₀_ρw))
      have hρw_le_q : (ρ w).asIdeal ≤ q := by
        have hsp : ρ w ⤳ ρ z' := hwz'.map ρ.continuous
        rw [hz'ρ] at hsp
        exact (PrimeSpectrum.le_iff_specializes (ρ w) ⟨q, inferInstance⟩).mpr hsp
      have hρw_lt_q : (ρ w).asIdeal < q :=
        lt_of_le_of_ne hρw_le_q fun heq => hρw_ne_zq (PrimeSpectrum.ext heq)
      have hρw_ht : (ρ w).asIdeal.height = 1 := by
        have hge1 : (1 : ℕ∞) ≤ (ρ w).asIdeal.height := by
          have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hρw_ne_bot)
          simpa using le_trans (by simp : (1 : ℕ∞) ≤ (⊥ : Ideal R).height + 1) this
        have hle1 : (ρ w).asIdeal.height ≤ 1 := by
          have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hρw_lt_q
          rw [hq] at h2
          cases hh : (ρ w).asIdeal.height with
          | top => rw [hh] at h2; exact absurd h2 (by decide)
          | coe n =>
            rw [hh] at h2
            have hn : n + 1 ≤ 2 := by exact_mod_cast h2
            have : n ≤ 1 := by omega
            exact_mod_cast this
        exact le_antisymm hle1 hge1
      have hρw_coh : Order.coheight (ρ w) = 1 := by
        let : Algebra R ((structurePresheafInCommRingCat R).stalk (ρ w)) :=
          (StructureSheaf.toStalk R (ρ w)).hom.toAlgebra
        let eSρw : S.presheaf.stalk (ρ w) ≃+* Localization.AtPrime (ρ w).asIdeal :=
          (StructureSheaf.stalkIso R (ρ w)).toRingEquiv.symm
        have hdim := ringKrullDim_stalk_eq_coheight (X := S) (ρ w)
        rw [ringKrullDim_eq_of_ringEquiv eSρw,
          IsLocalization.AtPrime.ringKrullDim_eq_height (ρ w).asIdeal, hρw_ht] at hdim
        exact_mod_cast hdim.symm
      -- Lift `(ρ w).asIdeal` to a height-1 prime `Q` of `A = R_q`.
      let Q : Ideal A := (ρ w).asIdeal.map (algebraMap R A)
      have hQ_disj : Disjoint (q.primeCompl : Set R) ((ρ w).asIdeal : Set R) :=
        Set.disjoint_left.mpr fun r hr hrm => hr (hρw_le_q hrm)
      have hQ_prime : Q.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl A (ρ w).asIdeal inferInstance hQ_disj
      have hQ_comap : Q.comap (algebraMap R A) = (ρ w).asIdeal :=
        Ideal.under_map_of_isLocalizationAtPrime _ hρw_le_q
      have hQ_ht : Q.height = 1 := by
        have hle_sub : q.primeCompl ≤ (ρ w).asIdeal.primeCompl := fun r hr hrm => hr (hρw_le_q hrm)
        let : Algebra A (Localization.AtPrime (ρ w).asIdeal) :=
          IsLocalization.localizationAlgebraOfSubmonoidLe A (Localization.AtPrime (ρ w).asIdeal)
            q.primeCompl (ρ w).asIdeal.primeCompl hle_sub
        have hdim_Q : ringKrullDim (Localization.AtPrime Q) = ringKrullDim (Localization.AtPrime (ρ w).asIdeal) := by
          haveI : (Q.comap (algebraMap R A)).IsPrime := hQ_comap.symm ▸ (ρ w).isPrime
          have eRaw := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q.primeCompl) Q
          have hdim_e : ringKrullDim (Localization.AtPrime (Q.comap (algebraMap R A))) =
              ringKrullDim (Localization.AtPrime Q) := ringKrullDim_eq_of_ringEquiv eRaw.toRingEquiv
          have hdim_ρw : ringKrullDim (Localization.AtPrime (Q.comap (algebraMap R A))) =
              ringKrullDim (Localization.AtPrime (ρ w).asIdeal) := by
            rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.comap (algebraMap R A)), IsLocalization.AtPrime.ringKrullDim_eq_height ((ρ w).asIdeal), hQ_comap]
          exact hdim_e.symm.trans hdim_ρw
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
          IsLocalization.AtPrime.ringKrullDim_eq_height (ρ w).asIdeal, hρw_ht] at hdim_Q
        exact_mod_cast hdim_Q
      -- Since `ρ` is iso near `ρ w`, `ρ.stalkMap w : O_{S, ρ w} ≅ O_{Yn, w}`!
      obtain ⟨s_w, hs_w, hiso_sw⟩ := hiso_codim1 (ρ w) hρw_coh
      have hρw_in_sw : ρ w ∈ (PrimeSpectrum.basicOpen s_w : S.Opens) := hs_w
      have hstalk_iso : IsIso (ρ.stalkMap w) := by
        let Usw : S.Opens := PrimeSpectrum.basicOpen s_w
        have : IsIso (ρ ∣_ Usw) := hiso_sw
        have hU : IsIso ((ρ ∣_ Usw).stalkMap (⟨w, hρw_in_sw⟩ : (ρ ⁻¹ᵁ Usw).toScheme)) :=
          (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (ρ ∣_ Usw))).2
            (⟨w, hρw_in_sw⟩ : (ρ ⁻¹ᵁ Usw).toScheme)
        exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
          (morphismRestrictStalkMap ρ Usw (⟨w, hρw_in_sw⟩ : (ρ ⁻¹ᵁ Usw).toScheme))).mp hU
      -- Ring isos `Localization.AtPrime Q ≃+* O_{S, ρ w} ≃+* O_{Yn, w} ≃+* Localization.AtPrime P.1`.
      let eSw : S.presheaf.stalk (ρ w) ≃+* Yn.presheaf.stalk w :=
        (asIso (ρ.stalkMap w)).commRingCatIsoToRingEquiv
      let : Algebra R ((structurePresheafInCommRingCat R).stalk (ρ w)) :=
        (StructureSheaf.toStalk R (ρ w)).hom.toAlgebra
      let eSRw : Localization.AtPrime (ρ w).asIdeal ≃+* S.presheaf.stalk (ρ w) :=
        (StructureSheaf.stalkIso R (ρ w)).toRingEquiv
      let : Algebra R' (Yn.presheaf.stalk w) := (Yn.presheaf.germ V w hwV).hom.toAlgebra
      have hloc_w : IsLocalization.AtPrime (Yn.presheaf.stalk w) P_R' := by
        simpa [hw_prime] using hV.isLocalization_stalk ⟨w, hwV⟩
      let eYnP : Yn.presheaf.stalk w ≃+* Localization.AtPrime P_R' :=
        (IsLocalization.algEquiv P_R'.primeCompl (Yn.presheaf.stalk w) (Localization.AtPrime P_R')).toRingEquiv
      have hle_sub' : q'.primeCompl ≤ P_R'.primeCompl := fun r hr hrm => hr (hPR'_le hrm)
      let : Algebra A' (Localization.AtPrime P_R') :=
        IsLocalization.localizationAlgebraOfSubmonoidLe A' (Localization.AtPrime P_R')
          q'.primeCompl P_R'.primeCompl hle_sub'
      have : IsScalarTower R' A' (Localization.AtPrime P_R') :=
        IsLocalization.localization_isScalarTower_of_submonoid_le A'
          (Localization.AtPrime P_R') q'.primeCompl P_R'.primeCompl hle_sub'
      let eP' : Localization.AtPrime P_R' ≃+* Localization.AtPrime P.1 :=
        (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q'.primeCompl) P.1).toRingEquiv
      have hle_sub : q.primeCompl ≤ (ρ w).asIdeal.primeCompl := fun r hr hrm => hr (hρw_le_q hrm)
      let : Algebra A (Localization.AtPrime (ρ w).asIdeal) :=
        IsLocalization.localizationAlgebraOfSubmonoidLe A (Localization.AtPrime (ρ w).asIdeal)
          q.primeCompl (ρ w).asIdeal.primeCompl hle_sub
      have : IsScalarTower R A (Localization.AtPrime (ρ w).asIdeal) :=
        IsLocalization.localization_isScalarTower_of_submonoid_le A
          (Localization.AtPrime (ρ w).asIdeal) q.primeCompl (ρ w).asIdeal.primeCompl hle_sub
      have eRawQ : Localization (Q.comap (algebraMap R A)).primeCompl ≃ₐ[R] Localization Q.primeCompl :=
        IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q.primeCompl) Q
      have hPrimeCompl : (Q.comap (algebraMap R A)).primeCompl = ((ρ w).asIdeal).primeCompl := by
        simp [hQ_comap]
      let eQae : Localization (ρ w).asIdeal.primeCompl ≃ₐ[R] Localization Q.primeCompl :=
        hPrimeCompl ▸ eRawQ
      let eQ : Localization.AtPrime Q ≃+* Localization.AtPrime (ρ w).asIdeal :=
        eQae.symm.toRingEquiv
      let eQP : Localization.AtPrime Q ≃+* Localization.AtPrime P.1 :=
        ((eQ.trans eSRw).trans eSw).trans (eYnP.trans eP')
      -- `eQP` sends `algebraMap R (Localization.AtPrime Q) r` to `algebraMap R' (Localization.AtPrime P.1) (φ_B (algebraMap R Bu r))`!
      have heQP_R : ∀ r : R,
          eQP (algebraMap A (Localization.AtPrime Q) (algebraMap R A r)) =
            algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' (φ_B (algebraMap R Bu r))) := fun r => by
        have h1 : eQ (algebraMap A (Localization.AtPrime Q) (algebraMap R A r)) =
            algebraMap R (Localization.AtPrime (ρ w).asIdeal) r := by
          have h1' : eQ (algebraMap R (Localization.AtPrime Q) r) =
              algebraMap R (Localization.AtPrime (ρ w).asIdeal) r :=
            AlgEquiv.commutes eQae.symm r
          rwa [← IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q) r]
        have h2 : eSRw (algebraMap R (Localization.AtPrime (ρ w).asIdeal) r) =
            S.presheaf.germ ⊤ (ρ w) trivial ((Scheme.ΓSpecIso (.of R)).inv r) :=
          (StructureSheaf.stalkIso R (ρ w)).commutes r
        have h3 : eSw (S.presheaf.germ ⊤ (ρ w) trivial ((Scheme.ΓSpecIso (.of R)).inv r)) =
            Yn.presheaf.germ V w hwV (φ_B (algebraMap R Bu r)) := by
          change (ρ.stalkMap w).hom (S.presheaf.germ ⊤ (ρ w) trivial ((Scheme.ΓSpecIso (.of R)).inv r)) = _
          rw [Scheme.Hom.germ_stalkMap_apply ρ ⊤ w trivial]
          have hres : Yn.presheaf.germ (ρ ⁻¹ᵁ ⊤) w trivial (ρ.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)) =
              Yn.presheaf.germ V w hwV (ρ.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv r)) := by
            change _ = Yn.presheaf.germ V w hwV (Yn.presheaf.map (homOfLE (le_top : V ≤ ρ ⁻¹ᵁ ⊤)).op
              (ρ.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)))
            exact (Yn.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ρ ⁻¹ᵁ ⊤)) w hwV _).symm
          rw [hres]
          congr 1
          exact (congrArg (fun f => f.hom r) hρ_appLE).symm
        have h4 : eYnP (Yn.presheaf.germ V w hwV (φ_B (algebraMap R Bu r))) =
            algebraMap R' (Localization.AtPrime P_R') (φ_B (algebraMap R Bu r)) :=
          AlgEquiv.commutes
            (IsLocalization.algEquiv P_R'.primeCompl (Yn.presheaf.stalk w) (Localization.AtPrime P_R')) _
        have h5 : eP' (algebraMap R' (Localization.AtPrime P_R') (φ_B (algebraMap R Bu r))) =
            algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' (φ_B (algebraMap R Bu r))) := by
          have h5' : eP' (algebraMap R' (Localization.AtPrime P_R') (φ_B (algebraMap R Bu r))) =
              algebraMap R' (Localization.AtPrime P.1) (φ_B (algebraMap R Bu r)) :=
            AlgEquiv.commutes (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q'.primeCompl) P.1) _
          rwa [← IsScalarTower.algebraMap_apply R' A' (Localization.AtPrime P.1)]
        change eP' (eYnP (eSw (eSRw (eQ _)))) = _
        rw [h1, h2, h3, h4, h5]
      -- Compute orders at `P` and `Q`!
      have : IsDiscreteValuationRing (Localization.AtPrime P.1) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one P.2.2 _
      have : IsDiscreteValuationRing (Localization.AtPrime Q) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hQ_ht _
      have hord_u : Ring.ord (Localization.AtPrime Q)
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A u₀)) =
          Ring.ord (Localization.AtPrime P.1)
            (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' u')) := by
        rw [← TauCeti.Ring.ord_ringEquiv eQP, heQP_R u₀]
      have hord_v : Ring.ord (Localization.AtPrime Q)
            (algebraMap A (Localization.AtPrime Q) (algebraMap R A v₀)) =
          Ring.ord (Localization.AtPrime P.1)
            (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' (u' * h'))) := by
        rw [← TauCeti.Ring.ord_ringEquiv eQP, heQP_R v₀, ← hmul_R']
      have hu'P_ne0 : algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' u') ≠ 0 := fun h0 =>
        hu'A'_ne0 (IsLocalization.injective _ P.1.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
      have hh'P_ne0 : algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' h') ≠ 0 := fun h0 =>
        hh'_ne0 (IsLocalization.injective A' q'.primeCompl_le_nonZeroDivisors
          (IsLocalization.injective _ P.1.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      have hord_v_sum :
          (Ring.ord (Localization.AtPrime Q) (algebraMap A (Localization.AtPrime Q) (algebraMap R A v₀))).toNat =
          (Ring.ord (Localization.AtPrime P.1) (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' u'))).toNat +
          (Ring.ord (Localization.AtPrime P.1) (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' h'))).toNat := by
        rw [hord_v, map_mul, map_mul, Ring.ord_mul (Localization.AtPrime P.1)
          (mem_nonZeroDivisors_of_ne_zero hh'P_ne0)]
        exact ENat.toNat_add (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hu'P_ne0))
          (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hh'P_ne0))
      have hu'_pos : 1 ≤ (Ring.ord (Localization.AtPrime P.1)
          (algebraMap A' (Localization.AtPrime P.1) (algebraMap R' A' u'))).toNat :=
        one_le_toNat_ringOrd_of_mem_maximalIdeal hu'P_ne0
          ((IsLocalization.AtPrime.map_eq_maximalIdeal P.1 (Localization.AtPrime P.1)).symm ▸
            Ideal.mem_map_of_mem _ hP_both.1)
      have hv₀_Q : algebraMap R A v₀ ∈ Q := by
        have hv'_P : u' * h' ∈ P_R' := Ideal.mul_mem_right h' P_R' hu'_P
        have hv₀_ρw : v₀ ∈ (ρ w).asIdeal := by
          rw [hρw_asIdeal]
          change φ_B (algebraMap R Bu v₀) ∈ P_R'
          rw [← hmul_R']
          exact hv'_P
        exact Ideal.mem_map_of_mem _ hv₀_ρw
      have hu₀_Q : algebraMap R A u₀ ∈ Q := Ideal.mem_map_of_mem _ hu₀_ρw
      refine ⟨⟨Q, hQ_prime, hQ_ht⟩, ⟨w, hwV, hw_prime, ?_⟩, ?_⟩
      · exact PrimeSpectrum.ext hQ_comap.symm
      · dsimp only [termA', termA]
        simp only [hP_both, hu₀_Q, hv₀_Q, and_self, ↓reduceIte]
        rw [hord_u, hord_v_sum]
        omega
    -- Choose `toQ : {P // termA' P ≠ 0} → {Q // ...}` and verify injectivity via `hiso_codim1`!
    choose toQ hw_spec hlt_Q using hstep
    have htoQ_inj : ∀ P₁ P₂ (h₁ : termA' P₁ ≠ 0) (h₂ : termA' P₂ ≠ 0),
        toQ P₁ h₁ = toQ P₂ h₂ → P₁ = P₂ := by
      intro P₁ P₂ h₁ h₂ heq
      obtain ⟨w₁, hw₁V, hw₁p, hρw₁⟩ := hw_spec P₁ h₁
      obtain ⟨w₂, hw₂V, hw₂p, hρw₂⟩ := hw_spec P₂ h₂
      have hρ_eq : ρ w₁ = ρ w₂ := by rw [hρw₁, hρw₂, heq]
      -- `ρ w₁` has coheight 1, so `ρ` is an isomorphism over a neighborhood `D(s)` of `ρ w₁` → `w₁ = w₂`!
      have hρw₁_coh : Order.coheight (ρ w₁) = 1 := by
        have : (ρ w₁).asIdeal.IsPrime := (ρ w₁).isPrime
        let Q₁ := toQ P₁ h₁
        have : Q₁.1.IsPrime := Q₁.2.1
        have hQ₁_comap : Q₁.1.comap (algebraMap R A) = (ρ w₁).asIdeal :=
          (congrArg PrimeSpectrum.asIdeal hρw₁).symm
        let : Algebra R ((structurePresheafInCommRingCat R).stalk (ρ w₁)) :=
          (StructureSheaf.toStalk R (ρ w₁)).hom.toAlgebra
        let eSρw₁ : S.presheaf.stalk (ρ w₁) ≃+* Localization.AtPrime (ρ w₁).asIdeal :=
          (StructureSheaf.stalkIso R (ρ w₁)).toRingEquiv.symm
        have hdim := ringKrullDim_stalk_eq_coheight (X := S) (ρ w₁)
        have hht : (ρ w₁).asIdeal.height = 1 := by
          have hle_q : (ρ w₁).asIdeal ≤ q := by
            rw [← hQ₁_comap]
            intro x hx; by_contra hx'
            exact Q₁.2.1.ne_top (Ideal.eq_top_of_isUnit_mem Q₁.1 hx
              (IsLocalization.map_units A (⟨x, hx'⟩ : q.primeCompl)))
          have hle_sub : q.primeCompl ≤ (ρ w₁).asIdeal.primeCompl := fun r hr hrm => hr (hle_q hrm)
          let : Algebra A (Localization.AtPrime (ρ w₁).asIdeal) :=
            IsLocalization.localizationAlgebraOfSubmonoidLe A (Localization.AtPrime (ρ w₁).asIdeal)
              q.primeCompl (ρ w₁).asIdeal.primeCompl hle_sub
          have hdim_Q : ringKrullDim (Localization.AtPrime Q₁.1) =
              ringKrullDim (Localization.AtPrime (ρ w₁).asIdeal) := by
            haveI : (Q₁.1.comap (algebraMap R A)).IsPrime := hQ₁_comap.symm ▸ (ρ w₁).isPrime
            have eRaw := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q.primeCompl) Q₁.1
            have hdim_e : ringKrullDim (Localization.AtPrime (Q₁.1.comap (algebraMap R A))) =
                ringKrullDim (Localization.AtPrime Q₁.1) := ringKrullDim_eq_of_ringEquiv eRaw.toRingEquiv
            have hdim_ρw : ringKrullDim (Localization.AtPrime (Q₁.1.comap (algebraMap R A))) =
                ringKrullDim (Localization.AtPrime (ρ w₁).asIdeal) := by
              rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q₁.1.comap (algebraMap R A)), IsLocalization.AtPrime.ringKrullDim_eq_height ((ρ w₁).asIdeal), hQ₁_comap]
            exact hdim_e.symm.trans hdim_ρw
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q₁.1, Q₁.2.2,
            IsLocalization.AtPrime.ringKrullDim_eq_height (ρ w₁).asIdeal] at hdim_Q
          exact_mod_cast hdim_Q.symm
        rw [ringKrullDim_eq_of_ringEquiv eSρw₁,
          IsLocalization.AtPrime.ringKrullDim_eq_height (ρ w₁).asIdeal, hht] at hdim
        exact_mod_cast hdim.symm
      obtain ⟨s_w, hs_w, hiso_sw⟩ := hiso_codim1 (ρ w₁) hρw₁_coh
      let Usw : S.Opens := PrimeSpectrum.basicOpen s_w
      have hw1_in : w₁ ∈ ρ ⁻¹ᵁ Usw := hs_w
      have hw2_in : w₂ ∈ ρ ⁻¹ᵁ Usw := show ρ w₂ ∈ Usw from hρ_eq ▸ hs_w
      have hval_eq : (ρ ∣_ Usw) (⟨w₁, hw1_in⟩ : (ρ ⁻¹ᵁ Usw).toScheme) =
          (ρ ∣_ Usw) (⟨w₂, hw2_in⟩ : (ρ ⁻¹ᵁ Usw).toScheme) := by
        apply Usw.ι.isOpenEmbedding.injective
        change (ρ ∣_ Usw ≫ Usw.ι) (⟨w₁, hw1_in⟩ : (ρ ⁻¹ᵁ Usw).toScheme) =
          (ρ ∣_ Usw ≫ Usw.ι) (⟨w₂, hw2_in⟩ : (ρ ⁻¹ᵁ Usw).toScheme)
        rw [morphismRestrict_ι]
        exact hρ_eq
      have hw_eq : w₁ = w₂ :=
        congrArg Subtype.val ((asIso (ρ ∣_ Usw)).hom.homeomorph.injective hval_eq)
      have hcomap_eq : P₁.1.comap (algebraMap R' A') = P₂.1.comap (algebraMap R' A') := by
        have h1 : hV.primeIdealOf ⟨w₁, hw₁V⟩ = hV.primeIdealOf ⟨w₂, hw₂V⟩ := by
          congr 1; exact Subtype.ext hw_eq
        rw [hw₁p, hw₂p] at h1
        exact congrArg PrimeSpectrum.asIdeal h1
      apply Subtype.ext
      rw [← IsLocalization.map_under q'.primeCompl _ P₁.1, ← IsLocalization.map_under q'.primeCompl _ P₂.1]
      exact congrArg _ hcomap_eq
    -- Compare the finite sums!
    rw [finsum_eq_sum _ hfinA', finsum_eq_sum _ hfinA]
    have hne : hfinA'.toFinset.Nonempty := Finset.ne_empty_iff_nonempty.mp hsupp_empty
    -- Use `hfinA'.toFinset.attach` to avoid needing a default `Q`.
    have hsum_lt : (∑ P ∈ hfinA'.toFinset.attach, termA' P.1) <
        ∑ P ∈ hfinA'.toFinset.attach, termA (toQ P.1 (hfinA'.mem_toFinset.mp P.2)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.attach_nonempty_iff.mpr hne) fun P _ =>
        hlt_Q P.1 (hfinA'.mem_toFinset.mp P.2)
    have hsum_le' : (∑ P ∈ hfinA'.toFinset.attach, termA (toQ P.1 (hfinA'.mem_toFinset.mp P.2))) ≤
        ∑ Q ∈ hfinA.toFinset, termA Q := by
      rw [← Finset.sum_image (f := termA) (g := fun P : {P // P ∈ hfinA'.toFinset} =>
        toQ P.1 (hfinA'.mem_toFinset.mp P.2)) (by
          intro P₁ _ P₂ _ heq
          exact Subtype.ext (htoQ_inj P₁.1 P₂.1 _ _ heq))]
      refine Finset.sum_le_sum_of_subset fun Q hQ => ?_
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hQ
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      have hposQ := hlt_Q P.1 (hfinA'.mem_toFinset.mp P.2)
      omega
    rw [Finset.sum_attach hfinA'.toFinset termA'] at hsum_lt
    exact lt_of_lt_of_le hsum_lt hsum_le'
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    q', hq'_max, hq', u', h', hu'_ne0, hh'_ne0, eZ, hlt_measure, ?_, ?_⟩
  · exact heZ_eval u₀
  · rw [hmul_R']; exact heZ_eval v₀

/-- **Horizontal component pushforward lemma for Way 2:** given a proper dominant morphism
`ρ : Yn ⟶ S` between 2-dimensional normal integral schemes locally of finite type over `K`, a
codimension-one point `y : Yn` whose image `p = ρ y` has codimension one in `S` and over a
neighbourhood of which `ρ` is an isomorphism, and a codimension-two point `z : S` with `p ⤳ z`,
pushing forward `div(tameResidue Yn y fY gY)` from `cycleComponent Yn y` along `ρ` evaluates at
`z` to `tameSymbolTerm (S.presheaf.stalk z) p_z _ fS_z gS_z`. -/
private lemma blowup_horizontal_pushforward_eq (K : Type u) [Field K]
    {Yn S : Scheme.{u}}
    [Yn.Over (Spec (.of K))] [S.Over (Spec (.of K))]
    [LocallyOfFiniteType (Yn ↘ Spec (.of K))] [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [AlgebraicGeometry.IsIntegral Yn] [AlgebraicGeometry.IsIntegral S] [IsNormalScheme Yn] [IsNormalScheme S]
    (ρ : Yn ⟶ S) [ρ.IsOver (Spec (.of K))] [IsProper ρ] [IsDominant ρ]
    [IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ)]
    (hdimYn : topologicalKrullDim Yn = 2) (hdimS : topologicalKrullDim S = 2)
    (y : Yn) (hy : Order.coheight y = 1)
    (hp : Order.coheight (ρ y) = 1) (z : S) (hz : Order.coheight z = 2) (hpz : ρ y ⤳ z)
    (hiso_y : IsIso (ρ.stalkMap y))
    (fS gS : S.functionFieldˣ) :
    haveI : IsLocallyNoetherian Yn := LocallyOfFiniteType.isLocallyNoetherian (Yn ↘ Spec (.of K))
    haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    haveI : IsLocallyNoetherian (cycleComponent Yn y) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y)
    haveI : IsNoetherianRing (S.presheaf.stalk z) := inferInstance
    haveI : IsIntegrallyClosed (S.presheaf.stalk z) := inferInstance
    haveI : Ring.KrullDimLE 2 (S.presheaf.stalk z) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
    let p_z : Ideal (S.presheaf.stalk z) :=
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (ρ y))).comap (S.presheaf.stalkSpecializes hpz).hom
    have hpz_ht : p_z.height = 1 := by
      have : p_z.IsPrime := inferInstance
      let : Algebra (S.presheaf.stalk z) (S.presheaf.stalk (ρ y)) :=
        (S.presheaf.stalkSpecializes hpz).hom.toAlgebra
      have hloc := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hpz
      have heq : ringKrullDim (S.presheaf.stalk (ρ y)) = ringKrullDim (Localization.AtPrime p_z) :=
        ringKrullDim_eq_of_ringEquiv
          (IsLocalization.algEquiv p_z.primeCompl (S.presheaf.stalk (ρ y))
            (Localization.AtPrime p_z)).toRingEquiv
      have h1 := ringKrullDim_stalk_eq_coheight (X := S) (ρ y)
      rw [hp, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p_z] at h1
      exact_mod_cast h1
    let eFracZ : S.functionField ≃+* FractionRing (S.presheaf.stalk z) :=
      (IsLocalization.algEquiv (nonZeroDivisors (S.presheaf.stalk z))
        S.functionField (FractionRing (S.presheaf.stalk z))).toRingEquiv
    let fY : Yn.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom.toMonoidHom fS
    let gY : Yn.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom.toMonoidHom gS
    AlgebraicCycle.map ρ height height
      (AlgebraicCycle.map (cycleComponentι Yn y) height height
        (AlgebraicCycle.div (tameResidue Yn y hy fY gY))) z =
      tameSymbolTerm (S.presheaf.stalk z) p_z hpz_ht
        (Units.map eFracZ.toMonoidHom fS) (Units.map eFracZ.toMonoidHom gS) := by
  dsimp only
  have : IsLocallyNoetherian Yn := LocallyOfFiniteType.isLocallyNoetherian (Yn ↘ Spec (.of K))
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  have : IsLocallyNoetherian (cycleComponent Yn y) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y)
  let W := cycleComponent Yn y
  let iW : W ⟶ Yn := cycleComponentι Yn y
  let : W.Over (Spec (.of K)) := ⟨iW ≫ Yn ↘ Spec (.of K)⟩
  have : iW.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : LocallyOfFiniteType (W ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (iW ≫ Yn ↘ Spec (.of K)))
  -- Factor `q_y = iW ≫ ρ` through its scheme-theoretic image `T`.
  set q_y : W ⟶ S := iW ≫ ρ with hqy
  let T : Scheme.{u} := q_y.image
  let π_y : W ⟶ T := q_y.toImage
  let j_y : T ⟶ S := q_y.imageι
  have hπj : π_y ≫ j_y = q_y := q_y.toImage_imageι
  let : T.Over (Spec (.of K)) := ⟨j_y ≫ S ↘ Spec (.of K)⟩
  have : j_y.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : π_y.IsOver (Spec (.of K)) := ⟨by
    change π_y ≫ j_y ≫ S ↘ Spec (.of K) = iW ≫ Yn ↘ Spec (.of K)
    rw [reassoc_of% hπj, hqy, Category.assoc, comp_over]⟩
  have : LocallyOfFiniteType (T ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (j_y ≫ S ↘ Spec (.of K)))
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of K))
  have : IsProper q_y := by rw [hqy]; infer_instance
  have : IsProper (π_y ≫ j_y) := by rw [hπj]; infer_instance
  have : IsProper π_y := IsProper.of_comp π_y j_y
  have hsurj : Function.Surjective π_y :=
    q_y.toImage_surjective_of_isClosed_range q_y.isClosedMap.isClosed_range
  have : IrreducibleSpace T := hsurj.irreducibleSpace π_y.continuous
  have : AlgebraicGeometry.IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced T
  have : IsDominant π_y := ⟨hsurj.denseRange⟩
  set ξW := genericPoint W with hξW
  set ξT := genericPoint T with hξT
  have hπξ : π_y ξW = ξT := π_y.genericPoint_eq_of_isDominant
  have hiWξ : iW ξW = y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have hjξ : j_y ξT = ρ y := by
    rw [← hπξ]
    change (π_y ≫ j_y) ξW = _
    rw [hπj, hqy]
    exact congrArg ρ hiWξ
  -- Both `W` and `T` have dimension 1.
  have hht_y : Order.height y = 1 := by
    have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K y
    rw [hy, hdimYn] at h
    exact enat_eq_sub_of_add_eq_withBot (k := 1) (m := 2) h
  have hht_p : Order.height (ρ y) = 1 := by
    have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K (ρ y)
    rw [hp, hdimS] at h
    exact enat_eq_sub_of_add_eq_withBot (k := 1) (m := 2) h
  have hdim_eq : topologicalKrullDim W = topologicalKrullDim T := by
    have hW0 : Order.coheight ξW = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
    have hT0 : Order.coheight ξT = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
    have hhtW : Order.height ξW = 1 := by
      rw [← Scheme.Hom.height_apply_eq_height iW ξW, hiWξ, hht_y]
    have hhtT : Order.height ξT = 1 := by
      rw [← Scheme.Hom.height_apply_eq_height j_y ξT, hjξ, hht_p]
    rw [← coheight_add_height_eq_topologicalKrullDim K ξW,
      ← coheight_add_height_eq_topologicalKrullDim K ξT, hW0, hT0, hhtW, hhtT]
  -- Apply `map_height_div_eq_div_norm`!
  let fY : Yn.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom.toMonoidHom fS
  let gY : Yn.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom.toMonoidHom gS
  let rW : W.functionFieldˣ := tameResidue Yn y hy fY gY
  let : Algebra T.functionField W.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y).hom.toAlgebra
  let rT : T.functionFieldˣ := Units.map (Algebra.norm T.functionField : W.functionField →* T.functionField) rW
  have hpush_eq : AlgebraicCycle.map ρ height height
        (AlgebraicCycle.map iW height height (AlgebraicCycle.div rW)) =
      AlgebraicCycle.map j_y height height (AlgebraicCycle.div rT) := by
    rw [← HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm K π_y hdim_eq rW,
      ← AlgebraicGeometry.AlgebraicCycle.map_height_comp K π_y j_y,
      ← AlgebraicGeometry.AlgebraicCycle.map_height_comp K iW ρ]
    have key : ∀ (f g : W ⟶ S) [QuasiCompact f] [QuasiCompact g], f = g →
        AlgebraicGeometry.AlgebraicCycle.map f height height (AlgebraicCycle.div rW) =
          AlgebraicGeometry.AlgebraicCycle.map g height height (AlgebraicCycle.div rW) := by
      rintro f g _ _ rfl; rfl
    exact key _ _ hπj.symm
  rw [hpush_eq]
  -- Show `π_y.functionFieldMap` is an isomorphism (since `ρ.stalkMap y` is iso, so `ρ.residueFieldMap y` is iso).
  have hres_iso_ρ : IsIso (ρ.residueFieldMap y) := by
    have : IsLocalHom (ρ.stalkMap y).hom := inferInstance
    have hbij : Function.Bijective (ρ.residueFieldMap y).hom := by
      let eSt : S.presheaf.stalk (ρ y) ≃+* Yn.presheaf.stalk y :=
        (asIso (ρ.stalkMap y)).commRingCatIsoToRingEquiv
      have hsurj_r : Function.Surjective (ρ.residueFieldMap y).hom := by
        intro x
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal (Yn.presheaf.stalk y)) x
        refine ⟨(S.residue (ρ y)).hom (eSt.symm a), ?_⟩
        rw [← ConcreteCategory.comp_apply, Scheme.residue_residueFieldMap, ConcreteCategory.comp_apply]
        change (Yn.residue y).hom (eSt (eSt.symm a)) = x
        rw [eSt.apply_symm_apply]
        exact ha
      exact ⟨(ρ.residueFieldMap y).hom.injective, hsurj_r⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hres_iso_iW : IsIso (iW.residueFieldMap ξW) :=
    AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks iW ξW
  have hres_iso_j : IsIso (j_y.residueFieldMap ξT) :=
    AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks j_y ξT
  have hres_comp :
      (S.residueFieldCongr hjξ).inv ≫ j_y.residueFieldMap ξT ≫
          (T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW =
        ρ.residueFieldMap y ≫ (Yn.residueFieldCongr hiWξ).inv ≫ iW.residueFieldMap ξW := by
    have haux : ∀ (f g : W ⟶ S) (hfg : f = g) (hf : f ξW = ρ y),
        (S.residueFieldCongr (show g ξW = ρ y from hfg ▸ hf)).inv ≫ g.residueFieldMap ξW =
        (S.residueFieldCongr hf).inv ≫ f.residueFieldMap ξW := by
      rintro f _ rfl _; rfl
    have hqξ : q_y ξW = ρ y := by rw [hqy]; exact congrArg ρ hiWξ
    have h1 := haux q_y (π_y ≫ j_y) hπj.symm hqξ
    have hπj_ξ : (π_y ≫ j_y) ξW = ρ y := by
      change j_y (π_y ξW) = ρ y; rw [hπξ, hjξ]
    have h2 : (S.residueFieldCongr hπj_ξ).inv ≫ (π_y ≫ j_y).residueFieldMap ξW =
        (S.residueFieldCongr hjξ).inv ≫ j_y.residueFieldMap ξT ≫
          (T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW := by
      have haux2 : ∀ {t : T} (ht : π_y ξW = t) (hjt : j_y t = ρ y),
          (S.residueFieldCongr (show (π_y ≫ j_y) ξW = ρ y from by change j_y (π_y ξW) = _; rw [ht, hjt])).inv ≫
            (π_y ≫ j_y).residueFieldMap ξW =
          (S.residueFieldCongr hjt).inv ≫ j_y.residueFieldMap t ≫
            (T.residueFieldCongr ht).inv ≫ π_y.residueFieldMap ξW := by
        rintro _ rfl hjt
        simp only [Scheme.residueFieldMap_comp, Scheme.residueFieldCongr_refl, Iso.refl_inv,
          Category.id_comp]
        rfl
      exact haux2 hπξ hjξ
    have h3 : (S.residueFieldCongr hqξ).inv ≫ q_y.residueFieldMap ξW =
        ρ.residueFieldMap y ≫ (Yn.residueFieldCongr hiWξ).inv ≫ iW.residueFieldMap ξW := by
      have haux3 : ∀ {u : Yn} (hu : iW ξW = u),
          (S.residueFieldCongr (show (iW ≫ ρ) ξW = ρ u from congrArg ρ hu)).inv ≫
            (iW ≫ ρ).residueFieldMap ξW =
          ρ.residueFieldMap u ≫ (Yn.residueFieldCongr hu).inv ≫ iW.residueFieldMap ξW := by
        rintro _ rfl
        simp only [Scheme.residueFieldMap_comp, Scheme.residueFieldCongr_refl, Iso.refl_inv,
          Category.id_comp]
        rfl
      exact haux3 hiWξ
    rw [← h2, h1, h3]
  have hres_iso_π : IsIso (π_y.residueFieldMap ξW) := by
    have hR : IsIso (ρ.residueFieldMap y ≫ (Yn.residueFieldCongr hiWξ).inv ≫ iW.residueFieldMap ξW) :=
      inferInstance
    rw [← hres_comp] at hR
    have hR1 : IsIso (j_y.residueFieldMap ξT ≫ (T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW) :=
      IsIso.of_isIso_comp_left (S.residueFieldCongr hjξ).inv _
    have hR2 : IsIso ((T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW) :=
      IsIso.of_isIso_comp_left (j_y.residueFieldMap ξT) _
    exact IsIso.of_isIso_comp_left (T.residueFieldCongr hπξ).inv _
  -- Commutative square relating `π_y.functionFieldMap` and `π_y.residueFieldMap ξW`.
  have hsq_ff :
      T.residue ξT ≫ (T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y) ≫ W.residue ξW := by
    have h1 : (T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom ≫ π_y.stalkMap ξW =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y) := by
      apply CommRingCat.hom_ext
      ext x
      have hx := Scheme.Hom.functionFieldMap_algebraMap_stalk π_y ξW
        ((T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom x)
      have halg_W : ∀ a : W.presheaf.stalk ξW,
          (W.presheaf.stalkSpecializes (genericPoint_specializes ξW)).hom a = a := fun a =>
        congrArg (fun (f : W.presheaf.stalk ξW ⟶ W.presheaf.stalk ξW) => f.hom a)
          (TopCat.Presheaf.stalkSpecializes_refl W.presheaf ξW)
      have halg_T : algebraMap (T.presheaf.stalk (π_y ξW)) T.functionField
          ((T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom x) = x := by
        rw [RingHom.algebraMap_toAlgebra]
        have haux_T : ∀ {t : T} (ht : π_y ξW = t) (y : T.presheaf.stalk t) (hsp : t ⤳ π_y ξW),
            (T.presheaf.stalkSpecializes hsp).hom ((T.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom y) = y := by
          rintro _ rfl y hsp
          simp
        exact haux_T hπξ x (genericPoint_specializes (π_y ξW))
      rw [halg_T] at hx
      change (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y).hom x =
        (W.presheaf.stalkSpecializes (genericPoint_specializes ξW)).hom
          ((π_y.stalkMap ξW).hom ((T.presheaf.stalkCongr (Inseparable.of_eq hπξ.symm)).hom x)) at hx
      rw [halg_W] at hx
      exact hx.symm
    rw [← h1, Category.assoc, ← Scheme.residue_residueFieldMap]
    have haux4 : ∀ {t : T} (ht : π_y ξW = t),
        T.residue t ≫ (T.residueFieldCongr ht).inv =
          (T.presheaf.stalkCongr (Inseparable.of_eq ht.symm)).hom ≫ T.residue (π_y ξW) := by
      rintro _ rfl; simp
    rw [← Category.assoc, haux4 hπξ, Category.assoc]
  have hW_iso : IsIso (W.residue ξW) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(W.residue ξW).hom.injective, Ideal.Quotient.mk_surjective⟩
  -- Hence `π_y.functionFieldMap` is bijective!
  have hπ_ff_bij : Function.Bijective (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y).hom := by
    have hT_iso : IsIso (T.residue ξT) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨(T.residue ξT).hom.injective, Ideal.Quotient.mk_surjective⟩
    have hL : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y ≫ W.residue ξW) := hsq_ff ▸ inferInstance
    have hff_iso : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y) := IsIso.of_isIso_comp_right (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y) (W.residue ξW)
    exact (ConcreteCategory.isIso_iff_bijective _).mp hff_iso
  -- Verify `hrT` for `ord_closedImmersion_eq_tameSymbolTerm`!
  refine ord_closedImmersion_eq_tameSymbolTerm K j_y hp hz hpz hjξ fS gS rT fun v hv => ?_
  have : IsDiscreteValuationRing (S.presheaf.stalk (ρ y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (ρ y) hp
  have : IsDiscreteValuationRing (Yn.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  -- Transport `v` along `ρ.stalkMap y` to `vY : (Yn.presheaf.stalk y)ˣ` and apply `tameResidue_eq_of_eq`!
  let eSt : S.presheaf.stalk (ρ y) ≃+* Yn.presheaf.stalk y :=
    (asIso (ρ.stalkMap y)).commRingCatIsoToRingEquiv
  let eFF : S.functionField ≃+* Yn.functionField :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ)).commRingCatIsoToRingEquiv
  have hcomm_ρ : ∀ x : S.presheaf.stalk (ρ y),
      eFF (algebraMap (S.presheaf.stalk (ρ y)) S.functionField x) =
        algebraMap (Yn.presheaf.stalk y) Yn.functionField (eSt x) := fun x =>
    Scheme.Hom.functionFieldMap_algebraMap_stalk ρ y x
  have hord_f : Ring.ordFrac (Yn.presheaf.stalk y) (fY : Yn.functionField) =
      Ring.ordFrac (S.presheaf.stalk (ρ y)) (fS : S.functionField) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eSt eFF.toRingHom hcomm_ρ (fS : S.functionField)
  have hord_g : Ring.ordFrac (Yn.presheaf.stalk y) (gY : Yn.functionField) =
      Ring.ordFrac (S.presheaf.stalk (ρ y)) (gS : S.functionField) :=
    TauCeti.Ring.ordFrac_map_of_ringEquiv eSt eFF.toRingHom hcomm_ρ (gS : S.functionField)
  let vY : (Yn.presheaf.stalk y)ˣ := Units.map eSt.toMonoidHom v
  have hvY : algebraMap (Yn.presheaf.stalk y) Yn.functionField vY.val =
      (gY : Yn.functionField) ^
        WithZero.log (Ring.ordFrac (Yn.presheaf.stalk y) (fY : Yn.functionField)) /
      (fY : Yn.functionField) ^
        WithZero.log (Ring.ordFrac (Yn.presheaf.stalk y) (gY : Yn.functionField)) := by
    rw [hord_f, hord_g]
    change algebraMap (Yn.presheaf.stalk y) Yn.functionField (eSt v.val) = _
    rw [← hcomm_ρ v.val, hv, map_div₀, map_zpow₀, map_zpow₀]
    rfl
  have hrW_eq := tameResidue_eq_of_eq Yn y hy fY gY vY hvY
  -- Evaluate `T.residue ξT rT` via `π_y.functionFieldMap rT = rW`!
  have hπ_rT : (AlgebraicGeometry.Scheme.Hom.functionFieldMap π_y).hom (rT : T.functionField) = (rW : W.functionField) := by
    change algebraMap T.functionField W.functionField (Algebra.norm T.functionField (rW : W.functionField)) = _
    rw [algebraNorm_eq_symm_of_bijective hπ_ff_bij]
    exact (RingEquiv.ofBijective (algebraMap T.functionField W.functionField) hπ_ff_bij).apply_symm_apply _
  apply ((T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW).hom.injective
  have hLHS : ((T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW).hom
      ((T.residue ξT).hom (rT : T.functionField)) =
      (W.residue ξW).hom (rW : W.functionField) := by
    have := congrArg (fun f => f.hom (rT : T.functionField)) hsq_ff
    simpa [hπ_rT] using this
  rw [hLHS]
  have hRHS : ((T.residueFieldCongr hπξ).inv ≫ π_y.residueFieldMap ξW).hom
      ((j_y.residueFieldMap ξT).hom ((S.residueFieldCongr hjξ).inv.hom ((S.residue (ρ y)).hom v.val))) =
      ((Yn.residueFieldCongr hiWξ).inv ≫ iW.residueFieldMap ξW).hom ((Yn.residue y).hom vY.val) := by
    have := congrArg (fun f => f.hom ((S.residue (ρ y)).hom v.val)) hres_comp
    have hρ_res : (ρ.residueFieldMap y).hom ((S.residue (ρ y)).hom v.val) =
        (Yn.residue y).hom vY.val := by
      have h := congrArg (fun f => f.hom v.val) (Scheme.residue_residueFieldMap ρ y)
      simpa [vY, eSt] using h
    simpa [hρ_res] using this
  rw [hRHS]
  dsimp only [rW]
  rw [hrW_eq]
  -- Unfold `cycleComponentFunctionFieldEquiv` on `(Yn.residue y).hom vY.val`!
  have hcc : (W.residue ξW).hom ((cycleComponentFunctionFieldEquiv y) ((Yn.residue y).hom vY.val)) =
      ((Yn.residueFieldCongr hiWξ).inv ≫ iW.residueFieldMap ξW).hom ((Yn.residue y).hom vY.val) := by
    change ((asIso (W.residue ξW)).inv ≫ (asIso (W.residue ξW)).hom)
      (((Yn.residueFieldCongr hiWξ).inv ≫ iW.residueFieldMap ξW).hom ((Yn.residue y).hom vY.val)) = _
    rw [Iso.inv_hom_id, ConcreteCategory.id_apply]
  exact hcc

/-- **2-dimensional affine normal case:** for a normal finite-type domain `R` over a field `K`
and a maximal ideal `q` of height two, `tameSymbolSum (Localization.AtPrime q) f' g' = 0`. -/
private theorem tameSymbolSum_spec_eq_zero_of_isMaximal (K : Type u) [Field K]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    [IsIntegrallyClosed R] (q : Ideal R) [q.IsMaximal] (hq : q.height = 2)
    (f' g' : (FractionRing (Localization.AtPrime q))ˣ) :
    haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
    haveI : IsNoetherianRing (Localization.AtPrime q) := inferInstance
    haveI : IsIntegrallyClosed (Localization.AtPrime q) :=
      isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
        q.primeCompl_le_nonZeroDivisors
    haveI : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
      rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
    tameSymbolSum (Localization.AtPrime q) f' g' = 0 := by
  classical
  -- Main strong induction on `m = commonOrderMeasure (Localization.AtPrime q) a₀ b₀` for `a₀, b₀ ∈ R \ {0}`.
  have hind : ∀ (m : ℕ) (R : Type u) [CommRing R] [IsDomain R] [Algebra K R]
      [Algebra.FiniteType K R] [IsIntegrallyClosed R]
      (q : Ideal R) [q.IsMaximal] (hq : q.height = 2)
      (a₀ b₀ : R) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0),
      haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
      haveI : IsNoetherianRing (Localization.AtPrime q) := inferInstance
      haveI : IsIntegrallyClosed (Localization.AtPrime q) :=
        isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
          q.primeCompl_le_nonZeroDivisors
      haveI : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
        rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
      commonOrderMeasure (Localization.AtPrime q)
          (algebraMap R (Localization.AtPrime q) a₀)
          (algebraMap R (Localization.AtPrime q) b₀) = m →
        tameSymbolSum (Localization.AtPrime q)
          (Units.mk0 (algebraMap (Localization.AtPrime q) (FractionRing (Localization.AtPrime q))
            (algebraMap R (Localization.AtPrime q) a₀)) (by
              intro h0
              have := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
              exact ha₀ (IsLocalization.injective (Localization.AtPrime q)
                q.primeCompl_le_nonZeroDivisors (this.trans (map_zero _).symm))))
          (Units.mk0 (algebraMap (Localization.AtPrime q) (FractionRing (Localization.AtPrime q))
            (algebraMap R (Localization.AtPrime q) b₀)) (by
              intro h0
              have := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
              exact hb₀ (IsLocalization.injective (Localization.AtPrime q)
                q.primeCompl_le_nonZeroDivisors (this.trans (map_zero _).symm)))) = 0 := by
    intro m
    refine Nat.strong_induction_on m fun m ih R _ _ _ _ _ q _ hq a₀ b₀ ha₀ hb₀ hm => ?_
    have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
    have : IsIntegrallyClosed (Localization.AtPrime q) :=
      isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
        q.primeCompl_le_nonZeroDivisors
    have : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
      rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
    let A := Localization.AtPrime q
    have haA : algebraMap R A a₀ ≠ 0 := fun h0 =>
      ha₀ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
    have hbA : algebraMap R A b₀ ≠ 0 := fun h0 =>
      hb₀ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
    by_cases hm0 : m = 0
    · -- Base case `m = 0`: `a₀` and `b₀` share no height-one prime in `A`, apply Module 1!
      subst hm0
      have hcop : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
          algebraMap R A a₀ ∉ p ∨ algebraMap R A b₀ ∉ p := by
        intro p hpP hp1
        by_contra! hboth
        have : IsDiscreteValuationRing (Localization.AtPrime p) :=
          IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp1 _
        have ha_p0 : algebraMap A (Localization.AtPrime p) (algebraMap R A a₀) ≠ 0 := fun h0 =>
          haA (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
        have ha_pm : algebraMap A (Localization.AtPrime p) (algebraMap R A a₀) ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mpr hboth.1
        have h1 : 1 ≤ (Ring.ord (Localization.AtPrime p)
            (algebraMap A (Localization.AtPrime p) (algebraMap R A a₀))).toNat :=
          one_le_toNat_ringOrd_of_mem_maximalIdeal ha_p0 ha_pm
        have hterm_pos : 1 ≤ (fun p' : {p : Ideal A // p.IsPrime ∧ p.height = 1} =>
            haveI : p'.1.IsPrime := p'.2.1
            haveI : IsDiscreteValuationRing (Localization.AtPrime p'.1) :=
              IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p'.2.2 _
            if algebraMap R A a₀ ∈ p'.1 ∧ algebraMap R A b₀ ∈ p'.1 then
              (Ring.ord (Localization.AtPrime p'.1)
                (algebraMap A (Localization.AtPrime p'.1) (algebraMap R A a₀))).toNat +
              (Ring.ord (Localization.AtPrime p'.1)
                (algebraMap A (Localization.AtPrime p'.1) (algebraMap R A b₀))).toNat
            else 0) ⟨p, hpP, hp1⟩ := by
          simp only [hboth, and_self, ↓reduceIte]
          omega
        have hle_sum : (fun p' : {p : Ideal A // p.IsPrime ∧ p.height = 1} =>
            haveI : p'.1.IsPrime := p'.2.1
            haveI : IsDiscreteValuationRing (Localization.AtPrime p'.1) :=
              IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p'.2.2 _
            if algebraMap R A a₀ ∈ p'.1 ∧ algebraMap R A b₀ ∈ p'.1 then
              (Ring.ord (Localization.AtPrime p'.1)
                (algebraMap A (Localization.AtPrime p'.1) (algebraMap R A a₀))).toNat +
              (Ring.ord (Localization.AtPrime p'.1)
                (algebraMap A (Localization.AtPrime p'.1) (algebraMap R A b₀))).toNat
            else 0) ⟨p, hpP, hp1⟩ ≤
            commonOrderMeasure A (algebraMap R A a₀) (algebraMap R A b₀) := by
          unfold commonOrderMeasure
          have hsupp := commonOrderMeasure_hasFiniteSupport A haA (algebraMap R A b₀)
          rw [finsum_eq_sum _ hsupp]
          have hmem : (⟨p, hpP, hp1⟩ : {p : _root_.Ideal A // p.IsPrime ∧ p.height = 1}) ∈ hsupp.toFinset := by
            refine hsupp.mem_toFinset.mpr ?_
            rw [Function.mem_support]
            change (if algebraMap R A a₀ ∈ p ∧ algebraMap R A b₀ ∈ p then _ else 0) ≠ 0
            simp only [hboth, and_self, ↓reduceIte]
            omega
          convert Finset.single_le_sum (f := fun p' : {p : _root_.Ideal A // p.IsPrime ∧ p.height = 1} =>
            haveI : p'.1.IsPrime := p'.2.1
            haveI : IsDiscreteValuationRing (Localization.AtPrime p'.1) :=
              IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p'.2.2 _
            if algebraMap R A a₀ ∈ p'.1 ∧ algebraMap R A b₀ ∈ p'.1 then
              (Ring.ord (Localization.AtPrime p'.1)
                (algebraMap A (Localization.AtPrime p'.1) (algebraMap R A a₀))).toNat +
              (Ring.ord (Localization.AtPrime p'.1)
                (algebraMap A (Localization.AtPrime p'.1) (algebraMap R A b₀))).toNat
            else 0) (fun _ _ => Nat.zero_le _) hmem
        change commonOrderMeasure A (algebraMap R A a₀) (algebraMap R A b₀) = 0 at hm
        omega
      exact tameSymbolSum_eq_zero_of_coprime A (algebraMap R A a₀) (algebraMap R A b₀) haA hbA hcop
    · -- Inductive step `m > 0`: blow up `Spec R` along `I = (a₀, b₀)` and normalize.
      -- Section A: Setup `S = Spec R`, blowup `π : Y ⟶ S`, normalization `ν : Ỹ ⟶ Y`, `ρ = ν ≫ π`.
      let I : _root_.Ideal R := Ideal.span ({a₀, b₀} : Set R)
      have hI_fg : I.FG := ⟨{a₀, b₀}, by simp [I]⟩
      have ha₀I : a₀ ∈ I := Ideal.subset_span (by simp)
      have hb₀I : b₀ ∈ I := Ideal.subset_span (by simp)
      let S : Scheme.{u} := Spec (.of R)
      let : S.Over (Spec (.of K)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
      have : LocallyOfFiniteType (S ↘ Spec (.of K)) := by
        change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R)))
        rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
        exact RingHom.finiteType_algebraMap.mpr inferInstance
      have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
      have : AlgebraicGeometry.IsIntegral S := inferInstance
      have : IsNormalScheme S := isNormalScheme_Spec (.of R)
      let z_q : S := ⟨q, inferInstance⟩
      have hz_q_ht : Order.height z_q = 0 := by
        rw [Order.height_eq_zero]
        intro w hw
        have hle : q ≤ w.asIdeal := (PrimeSpectrum.le_iff_specializes z_q w).mpr hw
        have heq : q = w.asIdeal := ‹q.IsMaximal›.eq_of_le w.isPrime.ne_top hle
        exact le_of_eq (PrimeSpectrum.ext heq)
      let : Algebra R ((structurePresheafInCommRingCat R).stalk z_q) :=
        (StructureSheaf.toStalk R z_q).hom.toAlgebra
      let eSpecA : S.presheaf.stalk z_q ≃+* A := (StructureSheaf.stalkIso R z_q).toRingEquiv.symm
      have hz_q_coh : Order.coheight z_q = 2 := by
        have hdim := ringKrullDim_stalk_eq_coheight (X := S) z_q
        rw [ringKrullDim_eq_of_ringEquiv eSpecA, IsLocalization.AtPrime.ringKrullDim_eq_height q,
          hq] at hdim
        exact_mod_cast hdim.symm
      have hdimS : topologicalKrullDim S = 2 := by
        have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K z_q
        rw [hz_q_coh, hz_q_ht] at h
        simpa using h.symm
      -- Blowup `Y = Proj (reesAlgebra.grade I)` and morphism `π : Y ⟶ S`.
      let Y : Scheme.{u} := Proj (reesAlgebra.grade I)
      let π : Y ⟶ S := Proj.toSpecCoeff (reesAlgebra.grade I)
      have : IsProper π := by
        change IsProper (Proj.toSpecCoeff (reesAlgebra.grade I))
        rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra]
        exact isProper_toSpecZero_reesAlgebra (I := I) hI_fg
      let : Y.Over (Spec (.of K)) := ⟨π ≫ S ↘ Spec (.of K)⟩
      have : π.IsOver (Spec (.of K)) := ⟨rfl⟩
      have : LocallyOfFiniteType (Y ↘ Spec (.of K)) :=
        inferInstanceAs (LocallyOfFiniteType (π ≫ S ↘ Spec (.of K)))
      have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
      -- Two affine charts covering `Y`.
      let B₁ := I.affineBlowup a₀ (Localization.Away a₀)
      let B₂ := I.affineBlowup b₀ (Localization.Away b₀)
      let ι₁ : Spec (.of B₁) ⟶ Y := affineBlowupι (Localization.Away a₀) ha₀I
      let ι₂ : Spec (.of B₂) ⟶ Y := affineBlowupι (Localization.Away b₀) hb₀I
      have hcoverY : ι₁.opensRange ⊔ ι₂.opensRange = ⊤ := by
        let s2 : Fin 2 → R := ![a₀, b₀]
        have hs2 : Ideal.span (Set.range s2) = I := by
          simp only [I]
          congr 1
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            fin_cases k <;> simp [s2]
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        have hsup := iSup_opensRange_affineBlowupι (I := I) hs2
        rw [eq_top_iff] at hsup ⊢
        intro y hy
        obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hsup hy)
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
      have : AlgebraicGeometry.IsIntegral Y := blowup_isIntegral R a₀ b₀ ha₀ hb₀
      -- Normalization `ν : Yn ⟶ Y` and composite `ρ = ν ≫ π : Yn ⟶ S`.
      have : IsAffineHom (Y.fromSpecStalk (genericPoint Y)) :=
        isAffineHom_fromSpecStalk_genericPoint Y
      have : IsLocallyNoetherian (Spec (Y.presheaf.stalk (genericPoint Y))) := inferInstance
      have : IsNormalScheme (Spec (Y.presheaf.stalk (genericPoint Y))) :=
        isNormalScheme_Spec (Y.presheaf.stalk (genericPoint Y))
      let Yn : Scheme.{u} := (Y.fromSpecStalk (genericPoint Y)).normalization
      let ν : Yn ⟶ Y := (Y.fromSpecStalk (genericPoint Y)).fromNormalization
      have : AlgebraicGeometry.IsIntegral Yn := inferInstance
      have : IsNormalScheme Yn := Scheme.Hom.isNormalScheme_normalization (Y.fromSpecStalk (genericPoint Y))
      have : IsFinite ν :=
        isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (Y ↘ Spec (.of K))
      have : IsProper ν := inferInstance
      have : IsModification ν := inferInstance
      let ρ : Yn ⟶ S := ν ≫ π
      let : Yn.Over (Spec (.of K)) := ⟨ρ ≫ S ↘ Spec (.of K)⟩
      have : ρ.IsOver (Spec (.of K)) := ⟨rfl⟩
      have : LocallyOfFiniteType (Yn ↘ Spec (.of K)) :=
        inferInstanceAs (LocallyOfFiniteType (ρ ≫ S ↘ Spec (.of K)))
      have : IsLocallyNoetherian Yn := LocallyOfFiniteType.isLocallyNoetherian (Yn ↘ Spec (.of K))
      have : IsProper ρ := inferInstance
      -- Section B: Local isomorphism over `D(s)` whenever `s * v₀ = c * u₀` with `{u₀, v₀} = {a₀, b₀}`.
      have hiso_of_mul_eq : ∀ (u₀ v₀ : R) (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
          (hI_eq : Ideal.span ({u₀, v₀} : Set R) = I) (s c : R) (hs : s ≠ 0)
          (hmul : s * v₀ = c * u₀),
          IsIso (ρ ∣_ (PrimeSpectrum.basicOpen s : S.Opens)) := by
        intro u₀ v₀ hu₀ hv₀ hI_eq s c hs hmul
        exact blowup_normalization_isIso_basicOpen R a₀ b₀ ha₀ hb₀ u₀ v₀ hu₀ hv₀ hI_eq s c hs hmul
      -- Consequences of `hiso_of_mul_eq`: birationality (`D(a₀*b₀)`) and codim-1 local isomorphisms.
      let Uab : S.Opens := PrimeSpectrum.basicOpen (a₀ * b₀)
      have hiso_ab : IsIso (ρ ∣_ Uab) :=
        hiso_of_mul_eq a₀ b₀ ha₀ hb₀ rfl (a₀ * b₀) (b₀ * b₀) (mul_ne_zero ha₀ hb₀) (by ring)
      have hUab_ne : Nonempty Uab :=
        ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => mul_ne_zero ha₀ hb₀ (Ideal.mem_bot.mp h)⟩⟩
      have hUab_dense : Dense (Uab : Set S) :=
        Uab.isOpen.dense ⟨hUab_ne.some.1, hUab_ne.some.2⟩
      have : IsDominant ρ := (isDominant_morphismRestrict_iff ρ hUab_dense).mp inferInstance
      have hρ_gen : ρ (genericPoint Yn) = genericPoint S := ρ.genericPoint_eq_of_isDominant
      have hgen_in_ab : genericPoint S ∈ Uab :=
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem Uab
      have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ) :=
        Scheme.Hom.isIso_functionFieldMap_of_isOpenImmersion_morphismRestrict ρ Uab
      have hdimYn : topologicalKrullDim Yn = 2 := by
        have : Nonempty (ρ ⁻¹ᵁ Uab) := ⟨(asIso (ρ ∣_ Uab)).inv hUab_ne.some⟩
        have h1 := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
          (Yn ↘ Spec (.of K)) (ρ ⁻¹ᵁ Uab).ι.isOpenEmbedding
        have h2 := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
          (S ↘ Spec (.of K)) Uab.ι.isOpenEmbedding
        have h3 : topologicalKrullDim (ρ ⁻¹ᵁ Uab) = topologicalKrullDim Uab :=
          (asIso (ρ ∣_ Uab)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
        rw [← h1, h3, h2, hdimS]
      have hiso_codim1 : ∀ p : S, Order.coheight p = 1 →
          ∃ s : R, s ∉ p.asIdeal ∧ IsIso (ρ ∣_ (PrimeSpectrum.basicOpen s : S.Opens)) :=
        blowup_normalization_isIso_basicOpen_of_coheight_eq_one R a₀ b₀ ha₀ hb₀
      -- Rational functions `fS, gS` on `S` and `fY, gY` on `Yn`.
      have hgerm_ne0 : ∀ r : R, r ≠ 0 →
          S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r) ≠ 0 := fun r hr h0 => by
        have h1 : (Scheme.ΓSpecIso (.of R)).inv r = 0 := S.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
        exact hr ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.injective (h1.trans (map_zero _).symm))
      let fS : S.functionFieldˣ :=
        Units.mk0 (S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv a₀)) (hgerm_ne0 a₀ ha₀)
      let gS : S.functionFieldˣ :=
        Units.mk0 (S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv b₀)) (hgerm_ne0 b₀ hb₀)
      let fY : Yn.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom.toMonoidHom fS
      let gY : Yn.functionFieldˣ := Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom.toMonoidHom gS
      -- Global finite supports `S_Yn : Finset Yn` and `S_S : Finset S`.
      have hfin_supp : ∀ (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W] [CompactSpace W]
          (f g : W.functionFieldˣ),
          {y : W | W.ord (f : W.functionField) y ≠ 0 ∨ W.ord (g : W.functionField) y ≠ 0}.Finite := by
        intro W _ _ _ f g
        have hloc : ∀ x : W, ∃ t ∈ nhds x,
            (t ∩ {y : W | W.ord (f : W.functionField) y ≠ 0 ∨ W.ord (g : W.functionField) y ≠ 0}).Finite := by
          intro x
          obtain ⟨tf, htf, hfinf⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord f x
          obtain ⟨tg, htg, hfing⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord g x
          refine ⟨tf ∩ tg, Filter.inter_mem htf htg, (hfinf.union hfing).subset ?_⟩
          rintro y ⟨⟨hyf, hyg⟩, hf | hg⟩
          · exact Or.inl ⟨hyf, hf⟩
          · exact Or.inr ⟨hyg, hg⟩
        choose t ht hfin using hloc
        obtain ⟨F, hFcov⟩ := isCompact_univ.elim_nhds_subcover t (fun x _ => ht x)
        refine (F.finite_toSet.biUnion fun x _ => hfin x).subset fun y hy => ?_
        have ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hFcov.2 (Set.mem_univ y))
        exact Set.mem_biUnion hxF ⟨hyx, hy⟩
      have : CompactSpace S := inferInstance
      have : CompactSpace Yn := by
        have : UniversallyClosed ρ := IsProper.toUniversallyClosed (self := ‹IsProper ρ›)
        exact isCompact_univ_iff.mp (by
          simpa using ρ.isProperMap.isCompact_preimage (isCompact_univ (X := S)))
      have hfin_Yn := hfin_supp Yn fY gY
      have hfin_S := hfin_supp S fS gS
      let S_Yn : Finset Yn := hfin_Yn.toFinset
      let S_S : Finset S := hfin_S.toFinset
      have hS_Yn_coh : ∀ y ∈ S_Yn, Order.coheight y = 1 := fun y hy => by
        by_contra hne1
        rcases hfin_Yn.mem_toFinset.mp hy with hf | hg
        · exact hf (Scheme.ord_eq_zero_of_coheight_neq_one hne1 _)
        · exact hg (Scheme.ord_eq_zero_of_coheight_neq_one hne1 _)
      have hS_S_coh : ∀ p ∈ S_S, Order.coheight p = 1 := fun p hp => by
        by_contra hne1
        rcases hfin_S.mem_toFinset.mp hp with hf | hg
        · exact hf (Scheme.ord_eq_zero_of_coheight_neq_one hne1 _)
        · exact hg (Scheme.ord_eq_zero_of_coheight_neq_one hne1 _)
      have hcyc_sum_apply : ∀ {W : Scheme.{u}} {ι : Type u} (s : Finset ι)
          (c : ι → AlgebraicCycle W ℤ) (x : W), (∑ i ∈ s, c i) x = ∑ i ∈ s, c i x := by
        intro W ι s c x
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (c a + ∑ i ∈ s, c i) x = _
          rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, ih]
      -- Define the global 0-cycle `α` on `Yn`.
      let α : AlgebraicCycle Yn ℤ :=
        ∑ y : S_Yn,
          haveI : IsLocallyNoetherian (cycleComponent Yn y.1) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
          AlgebraicCycle.map (cycleComponentι Yn y.1) height height
            (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY))
      -- **Way 1:** `(AlgebraicCycle.map ρ height height α) z_q = 0`.
      have hWay1 : AlgebraicCycle.map ρ height height α z_q = 0 := by
        rw [AlgebraicCycle.map_height_apply K]
        refine finsum_mem_eq_zero_of_forall_eq_zero fun z' hz' => ?_
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hz'
        by_cases hcoh_z' : Order.coheight z' = 2
        · -- `z'` has codimension 2: evaluate `α z'` via `finset_sum_cycleComponent_eq_tameSymbolSum` and apply `ih`!
          have hα_z' : α z' = 0 := by
            have hsum_apply : α z' =
                ∑ y : S_Yn,
                  haveI : IsLocallyNoetherian (cycleComponent Yn y.1) :=
                    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
                  AlgebraicCycle.map (cycleComponentι Yn y.1) height height
                    (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY)) z' :=
              hcyc_sum_apply Finset.univ _ z'
            rw [hsum_apply, finset_sum_cycleComponent_eq_tameSymbolSum K z' hcoh_z' fY gY S_Yn
              hS_Yn_coh (fun y hy => hfin_Yn.mem_toFinset.mpr hy)]
            -- Apply `blowup_chart_measure_lt` on whichever of the two charts `ι₁, ι₂` contains `ν z'`.
            have hchart_zero : ∀ (u₀ v₀ : R)
                (hpair : (u₀ = a₀ ∧ v₀ = b₀) ∨ (u₀ = b₀ ∧ v₀ = a₀))
                (hu₀I : u₀ ∈ I),
                ν z' ∈ (affineBlowupι (Localization.Away u₀) hu₀I).opensRange →
                (haveI : IsNoetherianRing (Yn.presheaf.stalk z') := inferInstance
                 haveI : IsIntegrallyClosed (Yn.presheaf.stalk z') := inferInstance
                 haveI : Ring.KrullDimLE 2 (Yn.presheaf.stalk z') := by
                   rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hcoh_z']; rfl
                 let eFracZ' : Yn.functionField ≃+* FractionRing (Yn.presheaf.stalk z') :=
                   (IsLocalization.algEquiv (nonZeroDivisors (Yn.presheaf.stalk z'))
                     Yn.functionField (FractionRing (Yn.presheaf.stalk z'))).toRingEquiv
                 tameSymbolSum (Yn.presheaf.stalk z')
                   (Units.map eFracZ'.toMonoidHom fY)
                   (Units.map eFracZ'.toMonoidHom gY) = 0) := by
              intro u₀ v₀ hpair hu₀I hz'_u
              have hm_pos : 0 < commonOrderMeasure A (algebraMap R A a₀) (algebraMap R A b₀) :=
                hm.symm ▸ Nat.pos_of_ne_zero hm0
              obtain ⟨R', _, _, _, _, _, q', _, hq', u', h', hu', hh', eZ, hlt, heu, hev⟩ :=
                blowup_chart_measure_lt K R q hq a₀ b₀ ha₀ hb₀ u₀ v₀ hpair hm_pos
                  z' hz' hcoh_z' hz'_u
              have : IsNoetherianRing R' := Algebra.FiniteType.isNoetherianRing K R'
              have : IsIntegrallyClosed (Localization.AtPrime q') :=
                isIntegrallyClosed_of_isLocalization (M := q'.primeCompl) (S := Localization.AtPrime q')
                  q'.primeCompl_le_nonZeroDivisors
              have : Ring.KrullDimLE 2 (Localization.AtPrime q') := by
                rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q', hq']; rfl
              have : Ring.KrullDimLE 2 (Yn.presheaf.stalk z') := by
                rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hcoh_z']; rfl
              let eFracZ' : Yn.functionField ≃+* FractionRing (Yn.presheaf.stalk z') :=
                (IsLocalization.algEquiv (nonZeroDivisors (Yn.presheaf.stalk z'))
                  Yn.functionField (FractionRing (Yn.presheaf.stalk z'))).toRingEquiv
              let eFrac : FractionRing (Yn.presheaf.stalk z') ≃+* FractionRing (Localization.AtPrime q') :=
                IsLocalization.ringEquivOfRingEquiv (FractionRing (Yn.presheaf.stalk z'))
                  (FractionRing (Localization.AtPrime q')) eZ
                  (MulEquivClass.map_nonZeroDivisors eZ)
              have hcomm : ∀ x : Yn.presheaf.stalk z',
                  eFrac (algebraMap (Yn.presheaf.stalk z') (FractionRing (Yn.presheaf.stalk z')) x) =
                    algebraMap (Localization.AtPrime q') (FractionRing (Localization.AtPrime q')) (eZ x) :=
                fun x => IsLocalization.ringEquivOfRingEquiv_eq _ x
              dsimp only
              rw [← tameSymbolSum_eq_of_ringEquiv eZ eFrac hcomm]
              -- Identify the images of `fY` and `gY` with `u'` and `u' * h'` (up to swap).
              have hmap_R : ∀ r : R, (hr : r ≠ 0) →
                  eFrac (eFracZ' ((AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom (S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)))) =
                    algebraMap (Localization.AtPrime q') (FractionRing (Localization.AtPrime q'))
                      (eZ (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))) := by
                intro r _
                have hgerm_ρ : (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ).hom (S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r)) =
                    Yn.germToFunctionField ⊤ (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) :=
                  congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of R)).inv r))
                    (Scheme.Hom.germToFunctionField_functionFieldMap ρ ⊤)
                have hsp_z' : Yn.germToFunctionField ⊤ (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
                    algebraMap (Yn.presheaf.stalk z') Yn.functionField
                      (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) :=
                  (Yn.presheaf.germ_stalkSpecializes_apply trivial (genericPoint_specializes z') _).symm
                rw [hgerm_ρ, hsp_z']
                have hcommZ : eFracZ' (algebraMap (Yn.presheaf.stalk z') Yn.functionField
                    (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))) =
                    algebraMap (Yn.presheaf.stalk z') (FractionRing (Yn.presheaf.stalk z'))
                      (Yn.presheaf.germ ⊤ z' trivial (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) :=
                  AlgEquiv.commutes
                    (IsLocalization.algEquiv (nonZeroDivisors (Yn.presheaf.stalk z'))
                      Yn.functionField (FractionRing (Yn.presheaf.stalk z'))) _
                rw [hcommZ, hcomm]
              let A' := Localization.AtPrime q'
              have hu'F : algebraMap A' (FractionRing A') (algebraMap R' A' u') ≠ 0 := fun h0 =>
                hu' (IsLocalization.injective A' q'.primeCompl_le_nonZeroDivisors
                  ((IsFractionRing.injective A' (FractionRing A') (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
              have hh'F : algebraMap A' (FractionRing A') (algebraMap R' A' h') ≠ 0 := fun h0 =>
                hh' (IsLocalization.injective A' q'.primeCompl_le_nonZeroDivisors
                  ((IsFractionRing.injective A' (FractionRing A') (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
              let uU : (FractionRing A')ˣ := Units.mk0 _ hu'F
              let hU : (FractionRing A')ˣ := Units.mk0 _ hh'F
              have hih_eq : tameSymbolSum A' uU hU = 0 :=
                ih _ (hm ▸ hlt) R' q' hq' u' h' hu' hh' rfl
              have hprod_eq : tameSymbolSum A' uU (uU * hU) = 0 := by
                rw [tameSymbolSum_mul_right, tameSymbolSum_self, zero_add, hih_eq]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have hf_eq : Units.map eFrac.toMonoidHom (Units.map eFracZ'.toMonoidHom fY) = uU := by
                  ext; exact (hmap_R u₀ ha₀).trans (by rw [heu]; rfl)
                have hg_eq : Units.map eFrac.toMonoidHom (Units.map eFracZ'.toMonoidHom gY) = uU * hU := by
                  ext
                  exact (hmap_R v₀ hb₀).trans (by rw [hev, map_mul, map_mul]; rfl)
                rw [hf_eq, hg_eq, hprod_eq]
              · have hf_eq : Units.map eFrac.toMonoidHom (Units.map eFracZ'.toMonoidHom fY) = uU * hU := by
                  ext
                  exact (hmap_R v₀ ha₀).trans (by rw [hev, map_mul, map_mul]; rfl)
                have hg_eq : Units.map eFrac.toMonoidHom (Units.map eFracZ'.toMonoidHom gY) = uU := by
                  ext; exact (hmap_R u₀ hb₀).trans (by rw [heu]; rfl)
                rw [hf_eq, hg_eq, tameSymbolSum_swap, hprod_eq, neg_zero]
            rcases (hcoverY ▸ trivial : ν z' ∈ ι₁.opensRange ⊔ ι₂.opensRange) with h1 | h2
            · exact hchart_zero a₀ b₀ (Or.inl ⟨rfl, rfl⟩) ha₀I h1
            · exact hchart_zero b₀ a₀ (Or.inr ⟨rfl, rfl⟩) hb₀I h2
          rw [hα_z', zero_mul]
        · -- `Order.coheight z' ≠ 2`: every term of `α` vanishes at `z'` (codim-1 components have div supported in codim 2)!
          have hα_z' : α z' = 0 := by
            dsimp only [α]
            rw [hcyc_sum_apply]
            refine Finset.sum_eq_zero fun y _ => ?_
            have : IsLocallyNoetherian (cycleComponent Yn y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
            let : (cycleComponent Yn y.1).Over (Spec (.of K)) :=
              ⟨cycleComponentι Yn y.1 ≫ Yn ↘ Spec (.of K)⟩
            have : (cycleComponentι Yn y.1).IsOver (Spec (.of K)) := ⟨rfl⟩
            have : LocallyOfFiniteType (cycleComponent Yn y.1 ↘ Spec (.of K)) :=
              inferInstanceAs (LocallyOfFiniteType (cycleComponentι Yn y.1 ≫ Yn ↘ Spec (.of K)))
            rw [AlgebraicCycle.map_height_apply K]
            refine finsum_mem_eq_zero_of_forall_eq_zero fun w hw => ?_
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
            have hw_coh_ne1 : Order.coheight w ≠ 1 := by
              intro hw1
              have hht_y : Order.height y.1 = 1 := by
                have h := coheight_add_height_eq_topologicalKrullDim K y.1
                rw [hS_Yn_coh y.1 y.2, hdimYn] at h
                exact enat_eq_sub_of_add_eq_withBot (k := 1) (m := 2) h
              have hdimC : topologicalKrullDim (cycleComponent Yn y.1) = 1 := by
                have h0 : Order.coheight (genericPoint (cycleComponent Yn y.1)) = 0 :=
                  Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
                have h := coheight_add_height_eq_topologicalKrullDim K (genericPoint (cycleComponent Yn y.1))
                have hgen : cycleComponentι Yn y.1 (genericPoint (cycleComponent Yn y.1)) = y.1 :=
                  Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y.1
                rw [h0, ← Scheme.Hom.height_apply_eq_height (cycleComponentι Yn y.1), hgen, hht_y] at h
                simpa using h.symm
              have hht_w : Order.height w = 0 := by
                have h := coheight_add_height_eq_topologicalKrullDim K w
                rw [hw1, hdimC] at h
                exact enat_eq_sub_of_add_eq_withBot (k := 1) (m := 1) h
              have hht_z' : Order.height z' = 0 := by
                rw [← hw, Scheme.Hom.height_apply_eq_height (cycleComponentι Yn y.1) w, hht_w]
              have hcoh2 : Order.coheight z' = 2 := by
                have h := coheight_add_height_eq_topologicalKrullDim K z'
                rw [hht_z', hdimYn] at h
                have h' : ((0 : ℕ∞) : WithBot ℕ∞) + (Order.coheight z' : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
                  rw [add_comm]; exact h
                exact enat_eq_sub_of_add_eq_withBot (k := 0) (m := 2) h'
              exact hcoh_z' hcoh2
            rw [AlgebraicCycle.div_apply, Scheme.ord_eq_zero_of_coheight_neq_one hw_coh_ne1 _, zero_mul]
          rw [hα_z', zero_mul]
      -- **Way 2:** `(AlgebraicCycle.map ρ height height α) z_q = tameSymbolSum A a₀ b₀`.
      have hWay2 : AlgebraicCycle.map ρ height height α z_q =
          tameSymbolSum A
            (Units.mk0 (algebraMap A (FractionRing A) (algebraMap R A a₀)) (by
              intro h0
              exact haA (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))))
            (Units.mk0 (algebraMap A (FractionRing A) (algebraMap R A b₀)) (by
              intro h0
              exact hbA (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm)))) := by
        -- Distribute `AlgebraicCycle.map ρ height height` over the finite sum `α`.
        have hmap_sum : AlgebraicCycle.map ρ height height α =
            ∑ y : S_Yn,
              haveI : IsLocallyNoetherian (cycleComponent Yn y.1) :=
                LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
              AlgebraicCycle.map ρ height height
                (AlgebraicCycle.map (cycleComponentι Yn y.1) height height
                  (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY))) := by
          dsimp only [α]
          have hmap_finset : ∀ (s : Finset S_Yn) (c : S_Yn → AlgebraicCycle Yn ℤ),
              AlgebraicCycle.map ρ height height (∑ y ∈ s, c y) =
                ∑ y ∈ s, AlgebraicCycle.map ρ height height (c y) := by
            intro s c
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty, Finset.sum_empty]
              ext x
              rw [AlgebraicCycle.map_height_apply K]
              simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, AlgebraicCycle.map_add, ih]
          exact hmap_finset Finset.univ _
        rw [hmap_sum, hcyc_sum_apply]
        -- Identify the nonzero terms with horizontal `y ∈ S_Yn` with `ρ y ⤳ z_q` and `coheight (ρ y) = 1`.
        let horiz : Finset S_Yn := Finset.univ.filter fun y : S_Yn => ρ y.1 ⤳ z_q ∧ Order.coheight (ρ y.1) = 1
        have hsum_horiz : (∑ y : S_Yn,
            haveI : IsLocallyNoetherian (cycleComponent Yn y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
            AlgebraicCycle.map ρ height height
              (AlgebraicCycle.map (cycleComponentι Yn y.1) height height
                (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY))) z_q) =
            ∑ y ∈ horiz,
              haveI : IsLocallyNoetherian (cycleComponent Yn y.1) :=
                LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
              AlgebraicCycle.map ρ height height
                (AlgebraicCycle.map (cycleComponentι Yn y.1) height height
                  (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY))) z_q := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
          have : IsLocallyNoetherian (cycleComponent Yn y.1) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
          by_cases hsp : ρ y.1 ⤳ z_q
          · -- `ρ y.1 ⤳ z_q` but `Order.coheight (ρ y.1) ≠ 1`: must have `ρ y.1 = z_q` (since `ρ y.1 ≠ genericPoint S`).
            have hcoh_ne1 : Order.coheight (ρ y.1) ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp, h1⟩)
            have hρy_ne_gen : ρ y.1 ≠ genericPoint S := by
              intro heq
              let Uab' : S.Opens := PrimeSpectrum.basicOpen (a₀ * b₀)
              have hy_in : y.1 ∈ ρ ⁻¹ᵁ Uab' := show ρ y.1 ∈ Uab' from heq.symm ▸ hgen_in_ab
              have hgen_in : genericPoint Yn ∈ ρ ⁻¹ᵁ Uab' := show ρ (genericPoint Yn) ∈ Uab' from hρ_gen.symm ▸ hgen_in_ab
              have hval : (ρ ∣_ Uab') (⟨y.1, hy_in⟩ : (ρ ⁻¹ᵁ Uab').toScheme) =
                  (ρ ∣_ Uab') (⟨genericPoint Yn, hgen_in⟩ : (ρ ⁻¹ᵁ Uab').toScheme) := by
                apply Uab'.ι.isOpenEmbedding.injective
                change (ρ ∣_ Uab' ≫ Uab'.ι) (⟨y.1, hy_in⟩ : (ρ ⁻¹ᵁ Uab').toScheme) =
                  (ρ ∣_ Uab' ≫ Uab'.ι) (⟨genericPoint Yn, hgen_in⟩ : (ρ ⁻¹ᵁ Uab').toScheme)
                rw [morphismRestrict_ι]
                exact heq.trans hρ_gen.symm
              have heq_y : y.1 = genericPoint Yn :=
                congrArg Subtype.val ((asIso (ρ ∣_ Uab')).hom.homeomorph.injective hval)
              have h0 : Order.coheight y.1 = 0 := heq_y ▸ Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
              rw [hS_Yn_coh y.1 y.2] at h0
              exact absurd h0 (by decide)
            have hρy_eq_zq : ρ y.1 = z_q := by
              by_contra hne
              have : (ρ y.1).asIdeal.IsPrime := (ρ y.1).isPrime
              have hle : (ρ y.1).asIdeal ≤ q := (PrimeSpectrum.le_iff_specializes (ρ y.1) z_q).mpr hsp
              have hlt : (ρ y.1).asIdeal < q := lt_of_le_of_ne hle fun he => hne (PrimeSpectrum.ext he)
              have hne_bot : (ρ y.1).asIdeal ≠ ⊥ := fun h0 => by
                have hgen_S : genericPoint S = ⟨⊥, Ideal.isPrime_bot⟩ :=
                  PrimeSpectrum.ext (le_antisymm
                    ((PrimeSpectrum.le_iff_specializes _ _).mpr
                      (genericPoint_specializes (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)))
                    bot_le)
                exact hρy_ne_gen (PrimeSpectrum.ext (h0.trans (congrArg PrimeSpectrum.asIdeal hgen_S).symm))
              have hht1 : (ρ y.1).asIdeal.height = 1 := by
                have hge1 : (1 : ℕ∞) ≤ (ρ y.1).asIdeal.height := by
                  have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne_bot)
                  simpa using le_trans (by simp : (1 : ℕ∞) ≤ (⊥ : Ideal R).height + 1) this
                have hle1 : (ρ y.1).asIdeal.height ≤ 1 := by
                  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
                  rw [hq] at h2
                  cases hh : (ρ y.1).asIdeal.height with
                  | top => rw [hh] at h2; exact absurd h2 (by decide)
                  | coe n =>
                    rw [hh] at h2
                    have hn : n + 1 ≤ 2 := by exact_mod_cast h2
                    have : n ≤ 1 := by omega
                    exact_mod_cast this
                exact le_antisymm hle1 hge1
              let : Algebra R ((structurePresheafInCommRingCat R).stalk (ρ y.1)) :=
                (StructureSheaf.toStalk R (ρ y.1)).hom.toAlgebra
              let eSρy : S.presheaf.stalk (ρ y.1) ≃+* Localization.AtPrime (ρ y.1).asIdeal :=
                (StructureSheaf.stalkIso R (ρ y.1)).toRingEquiv.symm
              have hdim := ringKrullDim_stalk_eq_coheight (X := S) (ρ y.1)
              rw [ringKrullDim_eq_of_ringEquiv eSρy,
                IsLocalization.AtPrime.ringKrullDim_eq_height (ρ y.1).asIdeal, hht1] at hdim
              exact hcoh_ne1 (by exact_mod_cast hdim.symm)
            -- Dimension drops from 1 to 0: apply `map_height_div_eq_zero_of_dim_ne`!
            have hdim_ne : Order.height (ρ (cycleComponentι Yn y.1 (genericPoint (cycleComponent Yn y.1)))) ≠
                Order.height (genericPoint (cycleComponent Yn y.1)) := by
              have hgen : cycleComponentι Yn y.1 (genericPoint (cycleComponent Yn y.1)) = y.1 :=
                Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y.1
              have hht_y : Order.height y.1 = 1 := by
                have h := coheight_add_height_eq_topologicalKrullDim K y.1
                rw [hS_Yn_coh y.1 y.2, hdimYn] at h
                exact enat_eq_sub_of_add_eq_withBot (k := 1) (m := 2) h
              rw [← Scheme.Hom.height_apply_eq_height (cycleComponentι Yn y.1), hgen, hρy_eq_zq, hz_q_ht, hht_y]
              decide
            rw [HodgeAtoms.AlgebraicCycle.map_height_div_eq_zero_of_dim_ne K ρ (cycleComponentι Yn y.1) hdim_ne]
            rfl
          · -- `¬ (ρ y.1 ⤳ z_q)`: `z_q ∉ ρ '' range (cycleComponentι Yn y.1)`, so pushforward vanishes at `z_q`!
            rw [AlgebraicCycle.map_height_apply K]
            refine finsum_mem_eq_zero_of_forall_eq_zero fun w hw => ?_
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
            have h0 : AlgebraicCycle.map (cycleComponentι Yn y.1) height height
                (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY)) w = 0 := by
              apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
              rintro ⟨t, rfl⟩
              apply hsp
              have hgen : cycleComponentι Yn y.1 (genericPoint (cycleComponent Yn y.1)) = y.1 :=
                Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y.1
              have hsp_y : y.1 ⤳ cycleComponentι Yn y.1 t := by
                have h1 := (genericPoint_specializes t).map (cycleComponentι Yn y.1).continuous
                rwa [hgen] at h1
              exact hw ▸ hsp_y.map ρ.continuous
            rw [h0, zero_mul]
        rw [hsum_horiz]
        -- Biject `horiz` with `S_S_spec := Finset.univ.filter (fun p : S_S => p.1 ⤳ z_q)`!
        let S_S_spec : Finset S_S := Finset.univ.filter fun p : S_S => p.1 ⤳ z_q
        -- Helper: for any `y : Yn` with `Order.coheight (ρ y) = 1`, `ρ.stalkMap y` is iso and `ord` agrees!
        have hstalk_of_coh1 : ∀ y : Yn, Order.coheight (ρ y) = 1 →
            IsIso (ρ.stalkMap y) ∧
            Yn.ord (fY : Yn.functionField) y = S.ord (fS : S.functionField) (ρ y) ∧
            Yn.ord (gY : Yn.functionField) y = S.ord (gS : S.functionField) (ρ y) ∧
            Order.coheight y = 1 := by
          intro y hρ1
          obtain ⟨s_y, hs_y, hiso_sy⟩ := hiso_codim1 (ρ y) hρ1
          let Usy : S.Opens := PrimeSpectrum.basicOpen s_y
          have hy_in : y ∈ ρ ⁻¹ᵁ Usy := hs_y
          have hst_iso : IsIso (ρ.stalkMap y) := by
            have : IsIso (ρ ∣_ Usy) := hiso_sy
            have hU : IsIso ((ρ ∣_ Usy).stalkMap (⟨y, hy_in⟩ : (ρ ⁻¹ᵁ Usy).toScheme)) :=
              (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (ρ ∣_ Usy))).2
                (⟨y, hy_in⟩ : (ρ ⁻¹ᵁ Usy).toScheme)
            exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
              (morphismRestrictStalkMap ρ Usy (⟨y, hy_in⟩ : (ρ ⁻¹ᵁ Usy).toScheme))).mp hU
          have hy1 : Order.coheight y = 1 := by
            have h1 := ringKrullDim_stalk_eq_coheight (X := Yn) y
            have h2 := ringKrullDim_stalk_eq_coheight (X := S) (ρ y)
            rw [hρ1, ringKrullDim_eq_of_ringEquiv (asIso (ρ.stalkMap y)).commRingCatIsoToRingEquiv,
              h1] at h2
            exact_mod_cast h2
          have : IsDiscreteValuationRing (S.presheaf.stalk (ρ y)) :=
            IsNormalScheme.isDiscreteValuationRing_stalk (ρ y) hρ1
          have : IsDiscreteValuationRing (Yn.presheaf.stalk y) :=
            IsNormalScheme.isDiscreteValuationRing_stalk y hy1
          let eSt : S.presheaf.stalk (ρ y) ≃+* Yn.presheaf.stalk y :=
            (asIso (ρ.stalkMap y)).commRingCatIsoToRingEquiv
          let eFF : S.functionField ≃+* Yn.functionField :=
            (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap ρ)).commRingCatIsoToRingEquiv
          have hcomm_ρ : ∀ x : S.presheaf.stalk (ρ y),
              eFF (algebraMap (S.presheaf.stalk (ρ y)) S.functionField x) =
                algebraMap (Yn.presheaf.stalk y) Yn.functionField (eSt x) := fun x =>
            Scheme.Hom.functionFieldMap_algebraMap_stalk ρ y x
          have hord_f : Yn.ord (fY : Yn.functionField) y = S.ord (fS : S.functionField) (ρ y) := by
            rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy1 _ fY.ne_zero,
              HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac (ρ y) hρ1 _ fS.ne_zero]
            change WithZero.log (Ring.ordFrac (Yn.presheaf.stalk y) (eFF (fS : S.functionField))) = _
            exact congrArg WithZero.log (TauCeti.Ring.ordFrac_map_of_ringEquiv eSt eFF.toRingHom hcomm_ρ (fS : S.functionField))
          have hord_g : Yn.ord (gY : Yn.functionField) y = S.ord (gS : S.functionField) (ρ y) := by
            rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy1 _ gY.ne_zero,
              HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac (ρ y) hρ1 _ gS.ne_zero]
            change WithZero.log (Ring.ordFrac (Yn.presheaf.stalk y) (eFF (gS : S.functionField))) = _
            exact congrArg WithZero.log (TauCeti.Ring.ordFrac_map_of_ringEquiv eSt eFF.toRingHom hcomm_ρ (gS : S.functionField))
          exact ⟨hst_iso, hord_f, hord_g, hy1⟩
        -- Match the sum over `horiz` with the sum over `S_S_spec` of `(cycleComponentι S p)_* div(tameResidue S p fS gS) z_q`!
        have hsum_eq_S' : (∑ y ∈ horiz,
            haveI : IsLocallyNoetherian (cycleComponent Yn y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Yn y.1)
            AlgebraicCycle.map ρ height height
              (AlgebraicCycle.map (cycleComponentι Yn y.1) height height
                (AlgebraicCycle.div (tameResidue Yn y.1 (hS_Yn_coh y.1 y.2) fY gY))) z_q) =
            ∑ p : S_S,
              haveI : IsLocallyNoetherian (cycleComponent S p.1) :=
                LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι S p.1)
              AlgebraicCycle.map (cycleComponentι S p.1) height height
                (AlgebraicCycle.div (tameResidue S p.1 (hS_S_coh p.1 p.2) fS gS)) z_q := by
          have hRHS_spec : (∑ p : S_S,
              haveI : IsLocallyNoetherian (cycleComponent S p.1) :=
                LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι S p.1)
              AlgebraicCycle.map (cycleComponentι S p.1) height height
                (AlgebraicCycle.div (tameResidue S p.1 (hS_S_coh p.1 p.2) fS gS)) z_q) =
              ∑ p ∈ S_S_spec,
                haveI : IsLocallyNoetherian (cycleComponent S p.1) :=
                  LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι S p.1)
                AlgebraicCycle.map (cycleComponentι S p.1) height height
                  (AlgebraicCycle.div (tameResidue S p.1 (hS_S_coh p.1 p.2) fS gS)) z_q := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnot => ?_
            have hnot_sp : ¬ (p.1 ⤳ z_q) := fun hsp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp⟩)
            have : IsLocallyNoetherian (cycleComponent S p.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι S p.1)
            apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
            rintro ⟨t, ht⟩
            apply hnot_sp
            have hgen : cycleComponentι S p.1 (genericPoint (cycleComponent S p.1)) = p.1 :=
              Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton p.1
            have h1 := (genericPoint_specializes t).map (cycleComponentι S p.1).continuous
            rw [hgen, ht] at h1
            exact h1
          rw [hRHS_spec]
          refine Finset.sum_bij
            (fun y hy => ⟨ρ y.1, hfin_S.mem_toFinset.mpr (by
              obtain ⟨_, hof, hog, _⟩ := hstalk_of_coh1 y.1 (Finset.mem_filter.mp hy).2.2
              show S.ord (fS : S.functionField) (ρ y.1) ≠ 0 ∨ S.ord (gS : S.functionField) (ρ y.1) ≠ 0
              rw [← hof, ← hog]
              exact hfin_Yn.mem_toFinset.mp y.2)⟩)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩)
            (fun y₁ hy₁ y₂ hy₂ heq => by
              have hρ_eq : ρ y₁.1 = ρ y₂.1 := congrArg Subtype.val heq
              obtain ⟨s_w, hs_w, hiso_sw⟩ := hiso_codim1 (ρ y₁.1) (Finset.mem_filter.mp hy₁).2.2
              let Usw : S.Opens := PrimeSpectrum.basicOpen s_w
              have h1 : y₁.1 ∈ ρ ⁻¹ᵁ Usw := hs_w
              have h2 : y₂.1 ∈ ρ ⁻¹ᵁ Usw := show ρ y₂.1 ∈ Usw from hρ_eq ▸ hs_w
              have hval : (ρ ∣_ Usw) (⟨y₁.1, h1⟩ : (ρ ⁻¹ᵁ Usw).toScheme) =
                  (ρ ∣_ Usw) (⟨y₂.1, h2⟩ : (ρ ⁻¹ᵁ Usw).toScheme) := by
                apply Usw.ι.isOpenEmbedding.injective
                change (ρ ∣_ Usw ≫ Usw.ι) (⟨y₁.1, h1⟩ : (ρ ⁻¹ᵁ Usw).toScheme) =
                  (ρ ∣_ Usw ≫ Usw.ι) (⟨y₂.1, h2⟩ : (ρ ⁻¹ᵁ Usw).toScheme)
                rw [morphismRestrict_ι]
                exact hρ_eq
              exact Subtype.ext (congrArg (fun x : (ρ ⁻¹ᵁ Usw).toScheme => x.1)
                ((asIso (ρ ∣_ Usw)).hom.homeomorph.injective hval)))
            (fun p hp => by
              have hp1 : Order.coheight p.1 = 1 := hS_S_coh p.1 p.2
              obtain ⟨s_p, hs_p, hiso_sp⟩ := hiso_codim1 p.1 hp1
              let Usp : S.Opens := PrimeSpectrum.basicOpen s_p
              let y0 : Yn := ((asIso (ρ ∣_ Usp)).inv (⟨p.1, hs_p⟩ : Usp.toScheme)).1
              have hρy0 : ρ y0 = p.1 := by
                change ((ρ ⁻¹ᵁ Usp).ι ≫ ρ) ((asIso (ρ ∣_ Usp)).inv (⟨p.1, hs_p⟩ : Usp.toScheme)) =
                  Usp.ι (⟨p.1, hs_p⟩ : Usp.toScheme)
                rw [← morphismRestrict_ι ρ Usp]
                change Usp.ι (((asIso (ρ ∣_ Usp)).inv ≫ (asIso (ρ ∣_ Usp)).hom) (⟨p.1, hs_p⟩ : Usp.toScheme)) =
                  Usp.ι (⟨p.1, hs_p⟩ : Usp.toScheme)
                rw [Iso.inv_hom_id]
                rfl
              obtain ⟨_, hof, hog, _⟩ := hstalk_of_coh1 y0 (hρy0 ▸ hp1)
              have hy0_mem : y0 ∈ S_Yn := hfin_Yn.mem_toFinset.mpr (by
                show Yn.ord (fY : Yn.functionField) y0 ≠ 0 ∨ Yn.ord (gY : Yn.functionField) y0 ≠ 0
                rw [hof, hog, hρy0]
                exact hfin_S.mem_toFinset.mp p.2)
              refine ⟨⟨y0, hy0_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hρy0 ▸ (Finset.mem_filter.mp hp).2, hρy0 ▸ hp1⟩, ?_⟩
              exact Subtype.ext hρy0)
            (fun y hy => by
              have hsp : ρ y.1 ⤳ z_q := (Finset.mem_filter.mp hy).2.1
              have hρ1 : Order.coheight (ρ y.1) = 1 := (Finset.mem_filter.mp hy).2.2
              obtain ⟨hiso_st, _, _, _⟩ := hstalk_of_coh1 y.1 hρ1
              rw [blowup_horizontal_pushforward_eq K ρ hdimYn hdimS y.1 (hS_Yn_coh y.1 y.2)
                hρ1 z_q hz_q_coh hsp hiso_st fS gS]
              exact (tameSymbolTerm_eq_ord_cycleComponent K hρ1 hz_q_coh hsp fS gS).symm)
        rw [hsum_eq_S', finset_sum_cycleComponent_eq_tameSymbolSum K z_q hz_q_coh fS gS S_S
          hS_S_coh (fun p hp => hfin_S.mem_toFinset.mpr hp)]
        -- Transport `tameSymbolSum (S.presheaf.stalk z_q) ...` to `tameSymbolSum A a₀ b₀` via `eSpecA`!
        let eFracZq : S.functionField ≃+* FractionRing (S.presheaf.stalk z_q) :=
          (IsLocalization.algEquiv (nonZeroDivisors (S.presheaf.stalk z_q))
            S.functionField (FractionRing (S.presheaf.stalk z_q))).toRingEquiv
        let eFracSA : FractionRing (S.presheaf.stalk z_q) ≃+* FractionRing A :=
          IsLocalization.ringEquivOfRingEquiv (FractionRing (S.presheaf.stalk z_q)) (FractionRing A)
            eSpecA (MulEquivClass.map_nonZeroDivisors eSpecA)
        have hcommSA : ∀ x : S.presheaf.stalk z_q,
            eFracSA (algebraMap (S.presheaf.stalk z_q) (FractionRing (S.presheaf.stalk z_q)) x) =
              algebraMap A (FractionRing A) (eSpecA x) :=
          fun x => IsLocalization.ringEquivOfRingEquiv_eq _ x
        have : Ring.KrullDimLE 2 (S.presheaf.stalk z_q) := by
          rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz_q_coh]; rfl
        rw [← tameSymbolSum_eq_of_ringEquiv eSpecA eFracSA hcommSA]
        have hval_S : ∀ r : R,
            eFracSA (eFracZq (S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r))) =
              algebraMap A (FractionRing A) (algebraMap R A r) := fun r => by
          have h1 : S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r) =
              algebraMap (S.presheaf.stalk z_q) S.functionField
                (S.presheaf.germ ⊤ z_q trivial ((Scheme.ΓSpecIso (.of R)).inv r)) :=
            (S.presheaf.germ_stalkSpecializes_apply trivial (genericPoint_specializes z_q) _).symm
          have h2 : eFracZq (algebraMap (S.presheaf.stalk z_q) S.functionField
              (S.presheaf.germ ⊤ z_q trivial ((Scheme.ΓSpecIso (.of R)).inv r))) =
              algebraMap (S.presheaf.stalk z_q) (FractionRing (S.presheaf.stalk z_q))
                (S.presheaf.germ ⊤ z_q trivial ((Scheme.ΓSpecIso (.of R)).inv r)) :=
            AlgEquiv.commutes
              (IsLocalization.algEquiv (nonZeroDivisors (S.presheaf.stalk z_q))
                S.functionField (FractionRing (S.presheaf.stalk z_q))) _
          have h3 : eSpecA (S.presheaf.germ ⊤ z_q trivial ((Scheme.ΓSpecIso (.of R)).inv r)) =
              algebraMap R A r := by
            exact (StructureSheaf.stalkIso R z_q).symm.commutes r
          rw [h1, h2, hcommSA, h3]
        congr 1
        · ext; exact hval_S a₀
        · ext; exact hval_S b₀
      rw [← hWay2, hWay1]
  -- Reduce arbitrary `f', g' : (FractionRing (Localization.AtPrime q))ˣ` to `a₀, b₀ ∈ R \ {0}`.
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
      q.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
  let A := Localization.AtPrime q
  have hinv_left : ∀ u v : (FractionRing A)ˣ,
      tameSymbolSum A u⁻¹ v = - tameSymbolSum A u v := fun u v => by
    have h := tameSymbolSum_mul_left A u⁻¹ u v
    rw [inv_mul_cancel, show (1 : (FractionRing A)ˣ) =
      Units.map (algebraMap A (FractionRing A)).toMonoidHom (1 : Aˣ) by ext; simp,
      tameSymbolSum_unit_left] at h
    linarith
  have hinv_right : ∀ u v : (FractionRing A)ˣ,
      tameSymbolSum A u v⁻¹ = - tameSymbolSum A u v := fun u v => by
    rw [tameSymbolSum_swap, hinv_left, tameSymbolSum_swap]
    ring
  have hdecomp : ∀ x : (FractionRing A)ˣ,
      ∃ (r₁ r₂ : R) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (u : Aˣ),
        x = Units.mk0 (algebraMap A (FractionRing A) (algebraMap R A r₁)) (by
              intro h0
              have := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
              exact hr₁ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
                (this.trans (map_zero _).symm))) *
            (Units.mk0 (algebraMap A (FractionRing A) (algebraMap R A r₂)) (by
              intro h0
              have := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
              exact hr₂ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
                (this.trans (map_zero _).symm))))⁻¹ *
            Units.map (algebraMap A (FractionRing A)).toMonoidHom u := by
    intro x
    obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (x : FractionRing A)
    dsimp only at hax
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, IsLocalization.mk'_zero] at hax
      exact x.ne_zero hax.symm
    have hs0 : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
    obtain ⟨⟨r₁, t₁⟩, hr₁⟩ := IsLocalization.mk'_surjective q.primeCompl a
    obtain ⟨⟨r₂, t₂⟩, hr₂⟩ := IsLocalization.mk'_surjective q.primeCompl s.1
    dsimp only at hr₁ hr₂
    have hr₁0 : r₁ ≠ 0 := by
      intro h0; rw [h0, IsLocalization.mk'_zero] at hr₁; exact ha0 hr₁.symm
    have hr₂0 : r₂ ≠ 0 := by
      intro h0; rw [h0, IsLocalization.mk'_zero] at hr₂; exact hs0 hr₂.symm
    have ht₁u : IsUnit (algebraMap R A t₁.1) := IsLocalization.map_units A t₁
    have ht₂u : IsUnit (algebraMap R A t₂.1) := IsLocalization.map_units A t₂
    refine ⟨r₁, r₂, hr₁0, hr₂0, ht₂u.unit * ht₁u.unit⁻¹, ?_⟩
    ext
    change (x : FractionRing A) =
      algebraMap A (FractionRing A) (algebraMap R A r₁) *
      (algebraMap A (FractionRing A) (algebraMap R A r₂))⁻¹ *
      algebraMap A (FractionRing A) (ht₂u.unit * ht₁u.unit⁻¹).val
    rw [← hax, IsFractionRing.mk'_eq_div, ← hr₁, ← hr₂]
    have ha_eq : a = algebraMap R A r₁ * (ht₁u.unit⁻¹).val := by
      apply ht₁u.mul_left_cancel
      rw [← hr₁, IsLocalization.mk'_spec', ← mul_assoc, mul_comm (algebraMap R A t₁.1),
        mul_assoc, show algebraMap R A t₁.1 * (ht₁u.unit⁻¹).val = 1 from ht₁u.unit.mul_inv, mul_one]
    have hs_eq : s.1 = algebraMap R A r₂ * (ht₂u.unit⁻¹).val := by
      apply ht₂u.mul_left_cancel
      rw [← hr₂, IsLocalization.mk'_spec', ← mul_assoc, mul_comm (algebraMap R A t₂.1),
        mul_assoc, show algebraMap R A t₂.1 * (ht₂u.unit⁻¹).val = 1 from ht₂u.unit.mul_inv, mul_one]
    rw [hr₁, hr₂, ha_eq, hs_eq, map_mul, map_mul, Units.val_mul, map_mul,
      show algebraMap A (FractionRing A) (ht₂u.unit⁻¹).val =
        (algebraMap A (FractionRing A) (ht₂u.unit).val)⁻¹ from
        map_units_inv (algebraMap A (FractionRing A)).toMonoidHom ht₂u.unit,
      div_eq_mul_inv, mul_inv, inv_inv]
    ring
  obtain ⟨r₁, r₂, hr₁, hr₂, u₁, hf'⟩ := hdecomp f'
  obtain ⟨s₁, s₂, hs₁, hs₂, u₂, hg'⟩ := hdecomp g'
  rw [hf', hg', tameSymbolSum_mul_left, tameSymbolSum_unit_left, add_zero,
    tameSymbolSum_mul_right, tameSymbolSum_unit_right, add_zero,
    tameSymbolSum_mul_left, tameSymbolSum_mul_right, tameSymbolSum_mul_right,
    hinv_left, hinv_right, hinv_right, hinv_left]
  have h00 : ∀ (a₀ b₀ : R) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0),
      tameSymbolSum A
        (Units.mk0 (algebraMap A (FractionRing A) (algebraMap R A a₀)) (by
          intro h0
          have := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
          exact ha₀ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
            (this.trans (map_zero _).symm))))
        (Units.mk0 (algebraMap A (FractionRing A) (algebraMap R A b₀)) (by
          intro h0
          have := IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
          exact hb₀ (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
            (this.trans (map_zero _).symm)))) = 0 := fun a₀ b₀ ha₀ hb₀ =>
    hind _ R q hq a₀ b₀ ha₀ hb₀ rfl
  rw [h00 r₁ s₁ hr₁ hs₁, h00 r₁ s₂ hr₁ hs₂, h00 r₂ s₁ hr₂ hs₁, h00 r₂ s₂ hr₂ hs₂]
  ring

/-- **Vanishing of the tame symbol sum at codimension-two points.** Let `X` be an integral normal
scheme locally of finite type over a field `k` and `z : X` a point of codimension two. Then the
tame symbol sum `tameSymbolSum (X.presheaf.stalk z) f g` vanishes for all units
`f, g : (FractionRing (X.presheaf.stalk z))ˣ`. -/
theorem tameSymbolSum_stalk_eq_zero (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [AlgebraicGeometry.IsIntegral X] [IsNormalScheme X] (z : X) (hz : Order.coheight z = 2)
    (f g : (FractionRing (X.presheaf.stalk z))ˣ) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI : IsNoetherianRing (X.presheaf.stalk z) := inferInstance
    haveI : IsIntegrallyClosed (X.presheaf.stalk z) := inferInstance
    haveI : Ring.KrullDimLE 2 (X.presheaf.stalk z) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]
      rfl
    tameSymbolSum (X.presheaf.stalk z) f g = 0 := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : Ring.KrullDimLE 2 (X.presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
  -- Step 1: 2-dimensional affine normal case at a closed point of height 2.
  have hdim2 : ∀ (K : Type u) [Field K] (R : Type u) [CommRing R] [IsDomain R]
      [Algebra K R] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
      (q : Ideal R) [q.IsMaximal] (hq : q.height = 2)
      (f' g' : (FractionRing (Localization.AtPrime q))ˣ),
      haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
      haveI : IsNoetherianRing (Localization.AtPrime q) := inferInstance
      haveI : IsIntegrallyClosed (Localization.AtPrime q) :=
        isIntegrallyClosed_of_isLocalization (M := q.primeCompl) (S := Localization.AtPrime q)
          q.primeCompl_le_nonZeroDivisors
      haveI : Ring.KrullDimLE 2 (Localization.AtPrime q) := by
        rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]
        rfl
      tameSymbolSum (Localization.AtPrime q) f' g' = 0 :=
    tameSymbolSum_spec_eq_zero_of_isMaximal
  -- Step 2: Reduce general `X` and codimension-2 point `z` to `hdim2` by taking a finite-type
  -- affine neighborhood `Spec R ∋ y` mapping to `z` and localizing `R` at `k[T₀] \ {0}` for a
  -- maximal algebraically independent subset `T₀` of generators of `R / k` inside `κ(y)`.
  obtain ⟨R, gOpen, _, y, φ, _, hyz, hRft⟩ :=
    (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType z
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hRft
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : AlgebraicGeometry.IsReduced (Spec R) := isReduced_of_isOpenImmersion gOpen
  have : IrreducibleSpace (Spec R) :=
    { toNonempty := ⟨y⟩
      isPreirreducible_univ := fun u v hu hv hnu hnv => by
        obtain ⟨u0, hu0⟩ := hnu
        obtain ⟨v0, hv0⟩ := hnv
        obtain ⟨w, -, ⟨x1, hx1, rfl⟩, ⟨x2, hx2, hx12⟩⟩ := PreirreducibleSpace.isPreirreducible_univ
          (gOpen '' u) (gOpen '' v)
          (gOpen.isOpenEmbedding.isOpenMap u hu) (gOpen.isOpenEmbedding.isOpenMap v hv)
          ⟨gOpen u0, trivial, u0, hu0.2, rfl⟩ ⟨gOpen v0, trivial, v0, hv0.2, rfl⟩
        have hxeq : x1 = x2 := gOpen.isOpenEmbedding.injective hx12.symm
        exact ⟨x1, trivial, hx1, hxeq ▸ hx2⟩ }
  have : AlgebraicGeometry.IsIntegral (Spec R) := isIntegral_of_irreducibleSpace_of_isReduced (Spec R)
  have : IsDomain R :=
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain (A := R) (B := Γ(Spec R, ⊤))
  have : IsNormalScheme (Spec R) := IsNormalScheme.of_isOpenImmersion gOpen
  have : IsIntegrallyClosed R :=
    (isNormalScheme_Spec_iff R).mp inferInstance
  set q : Ideal R := y.asIdeal with hq_def
  have : q.IsPrime := y.isPrime
  let : Algebra R ((structurePresheafInCommRingCat R).stalk y) :=
    (StructureSheaf.toStalk R y).hom.toAlgebra
  let eSpecStalk : ((Spec R).presheaf.stalk y) ≃+* Localization.AtPrime q :=
    (StructureSheaf.stalkIso R y).toRingEquiv.symm
  have hq_ht : q.height = 2 := by
    have hco : Order.coheight y = 2 := by
      rw [← hyz] at hz
      rwa [coheight_eq_of_isOpenImmersion gOpen] at hz
    have hdim := ringKrullDim_stalk_eq_coheight (X := Spec R) y
    have hloc_dim : ringKrullDim ((Spec R).presheaf.stalk y) = ringKrullDim (Localization.AtPrime q) :=
      ringKrullDim_eq_of_ringEquiv eSpecStalk
    rw [hco, hloc_dim, IsLocalization.AtPrime.ringKrullDim_eq_height q] at hdim
    exact_mod_cast hdim
  -- Choose a finite set `S` of `k`-algebra generators of `R`, and a maximal subset `T₀ ⊆ S`
  -- whose image in `κ = q.ResidueField` is algebraically independent over `k`.
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType k R›.out
  let κ := q.ResidueField
  let : Algebra k κ := ((algebraMap R κ).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let valid : Finset (Finset R) :=
    S.powerset.filter fun T => AlgebraicIndependent k (fun x : T => algebraMap R κ x.1)
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), ?_⟩⟩
    exact algebraicIndependent_empty_type (K := k) (A := κ)
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  have hT₀_sub : T₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀_mem).1
  have hT₀_indep : AlgebraicIndependent k (fun x : T₀ => algebraMap R κ x.1) :=
    (Finset.mem_filter.mp hT₀_mem).2
  -- Helper: composing an `AlgHom` with `MvPolynomial.aeval`.
  have haeval_comp : ∀ {σ A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (f : A →ₐ[k] B) (v : σ → A) (F : MvPolynomial σ k),
      f (MvPolynomial.aeval v F) = MvPolynomial.aeval (fun i => f (v i)) F := by
    intro σ A B _ _ _ _ f v F
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ => simp [map_mul, hp₁]
  -- Let `P = k[T₀] ⊆ R`. Since `T₀` is algebraically independent in `κ`, `P → κ` is injective,
  -- so `P \ {0}` is disjoint from `q`.
  let P : Subalgebra k R := Algebra.adjoin k (T₀ : Set R)
  have hP_inj : Function.Injective ((algebraMap R κ).comp P.val.toRingHom) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    have hsurj : Function.Surjective
        (MvPolynomial.aeval (R := k) (S₁ := P) (fun x : T₀ => (⟨x.1, Algebra.subset_adjoin x.2⟩ : P))) := by
      have hrange : (MvPolynomial.aeval (R := k) (S₁ := P)
          (fun x : T₀ => (⟨x.1, Algebra.subset_adjoin x.2⟩ : P))).range = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨r, hr⟩ _
        have hr' : r ∈ (MvPolynomial.aeval (R := k) (S₁ := R) (fun x : T₀ => x.1)).range := by
          have : Algebra.adjoin k (T₀ : Set R) ≤
              (MvPolynomial.aeval (R := k) (S₁ := R) (fun x : T₀ => x.1)).range := by
            rw [Algebra.adjoin_le_iff]
            intro t ht
            exact ⟨MvPolynomial.X ⟨t, ht⟩, by simp⟩
          exact this hr
        obtain ⟨F, hF⟩ := hr'
        refine ⟨F, Subtype.ext ?_⟩
        change P.val (MvPolynomial.aeval (fun x : T₀ => (⟨x.1, Algebra.subset_adjoin x.2⟩ : P)) F) = r
        rw [haeval_comp P.val]
        exact hF
      intro x
      exact hrange.ge trivial
    obtain ⟨F, rfl⟩ := hsurj a
    have hF0 : MvPolynomial.aeval (R := k) (fun x : T₀ => algebraMap R κ x.1) F = 0 := by
      have hcomp : ((algebraMap R κ).comp P.val.toRingHom)
          (MvPolynomial.aeval (R := k) (S₁ := P) (fun x : T₀ => (⟨x.1, Algebra.subset_adjoin x.2⟩ : P)) F) =
          MvPolynomial.aeval (R := k) (fun x : T₀ => algebraMap R κ x.1) F := by
        change (IsScalarTower.toAlgHom k R κ |>.comp P.val)
          (MvPolynomial.aeval (R := k) (S₁ := P) (fun x : T₀ => (⟨x.1, Algebra.subset_adjoin x.2⟩ : P)) F) = _
        rw [haeval_comp]
        rfl
      rwa [← hcomp]
    have hFz : F = 0 := algebraicIndependent_iff.mp hT₀_indep F hF0
    rw [hFz, map_zero]
  let M : Submonoid R := (nonZeroDivisors P).map P.val.toMonoidHom
  have hM_le_q : M ≤ q.primeCompl := by
    rintro _ ⟨p, hp, rfl⟩ hpq
    have hpq' : p.1 ∈ q := hpq
    have h0 : ((algebraMap R κ).comp P.val.toRingHom) p = 0 := by
      change algebraMap R κ p.1 = 0
      rw [← Ideal.algebraMap_quotient_residueField_mk q p.1,
        Ideal.Quotient.eq_zero_iff_mem.mpr hpq', map_zero]
    exact nonZeroDivisors.ne_zero hp (hP_inj (h0.trans (map_zero _).symm))
  have hM_le_nzd : M ≤ nonZeroDivisors R := hM_le_q.trans q.primeCompl_le_nonZeroDivisors
  -- Localize `R` at `M` to get a finite-type normal `K = Frac(P)`-algebra `R'`.
  let K := FractionRing P
  let R' := Localization M
  have : IsDomain R' := IsLocalization.isDomain_of_le_nonZeroDivisors R' hM_le_nzd
  have : IsIntegrallyClosed R' :=
    isIntegrallyClosed_of_isLocalization (M := M) (S := R') hM_le_nzd
  let toR' : K →+* R' :=
    IsLocalization.lift (M := nonZeroDivisors P) (g := (algebraMap R R').comp P.val.toRingHom)
      (fun s => IsLocalization.map_units (M := M) R' ⟨s.1.1, Submonoid.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩)
  let : Algebra K R' := toR'.toAlgebra
  have hKR'_eq : ∀ p : P, algebraMap K R' (algebraMap P K p) = algebraMap R R' p.1 := fun p =>
    IsLocalization.lift_eq _ p
  have hk_tower_KR' : IsScalarTower k K R' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap R R' (algebraMap k R c) =
      algebraMap K R' (algebraMap P K (algebraMap k P c))
    rw [hKR'_eq]
    rfl
  have hR'_gen : Algebra.adjoin K ((S.image (algebraMap R R') : Finset R') : Set R') = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    dsimp only
    obtain ⟨p, hp, hm⟩ := m.2
    have hm' : m.1 = p.1 := hm.symm
    have hmk_eq : IsLocalization.mk' R' r m =
        algebraMap K R' (IsLocalization.mk' K 1 ⟨p, hp⟩) * algebraMap R R' r := by
      have hmul : algebraMap K R' (algebraMap P K p) *
          algebraMap K R' (IsLocalization.mk' K 1 ⟨p, hp⟩) = 1 := by
        rw [← map_mul, show algebraMap P K p * IsLocalization.mk' K 1 ⟨p, hp⟩ = 1 from
          (IsLocalization.mk'_spec' K 1 ⟨p, hp⟩).trans (map_one _), map_one]
      have hmul2 : algebraMap R R' m.1 * IsLocalization.mk' R' r m = algebraMap R R' r :=
        IsLocalization.mk'_spec' R' r m
      have hm_eq : algebraMap R R' m.1 = algebraMap K R' (algebraMap P K p) := by
        rw [hKR'_eq p, hm']
      have hunit : IsUnit (algebraMap R R' m.1) := IsLocalization.map_units R' m
      apply hunit.mul_left_cancel
      rw [hmul2, ← mul_assoc, hm_eq, hmul, one_mul]
    rw [hmk_eq]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    have hr_mem : r ∈ Algebra.adjoin k (S : Set R) := hS ▸ trivial
    have hle : Algebra.adjoin k (S : Set R) ≤
        Subalgebra.comap (IsScalarTower.toAlgHom k R R')
          ((Algebra.adjoin K ((S.image (algebraMap R R') : Finset R') : Set R')).restrictScalars k) := by
      rw [Algebra.adjoin_le_iff]
      intro s hs
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    exact hle hr_mem
  have hR'_ft : Algebra.FiniteType K R' := ⟨⟨S.image (algebraMap R R'), hR'_gen⟩⟩
  -- Let `q' = q R'`, a prime ideal of `R'`.
  let q' : Ideal R' := Ideal.map (algebraMap R R') q
  have hdisj : Disjoint (M : Set R) (q : Set R) :=
    Set.disjoint_left.mpr fun _ hm hq => hM_le_q hm hq
  have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M R' q inferInstance hdisj
  -- Show `Localization.AtPrime q' ≃+* Localization.AtPrime q` and deduce `q'.height = 2`.
  have hcomap_q' : Ideal.comap (algebraMap R R') q' = q := by
    ext r
    rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff M R']
    constructor
    · rintro ⟨⟨a, m⟩, h⟩
      have hmul : algebraMap R R' (m.1 * r) = algebraMap R R' a.1 := by
        rw [map_mul, mul_comm]
        exact h
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists M R').mp hmul
      have hmem : (t.1 * m.1) * r ∈ q := by
        have : t.1 * (m.1 * r) = t.1 * a.1 := ht
        rw [mul_assoc, this]
        exact Ideal.mul_mem_left q t.1 a.2
      have htm : t.1 * m.1 ∉ q := q.primeCompl.mul_mem (hM_le_q t.2) (hM_le_q m.2)
      exact (‹q.IsPrime›.mem_or_mem hmem).resolve_left htm
    · intro hr
      exact ⟨⟨⟨r, hr⟩, 1⟩, by simp⟩
  let : Algebra R' (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe R' (Localization.AtPrime q) M q.primeCompl
      hM_le_q
  have : IsScalarTower R R' (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R' (Localization.AtPrime q) M
      q.primeCompl hM_le_q
  have hloc_q'_q : IsLocalization.AtPrime (Localization.AtPrime q) q' := by
    have h1 := IsLocalization.isLocalization_of_submonoid_le R' (Localization.AtPrime q) M
      q.primeCompl hM_le_q
    refine IsLocalization.isLocalization_of_is_exists_mul_mem (Localization.AtPrime q)
      (q.primeCompl.map (algebraMap R R')) q'.primeCompl ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      intro hmem
      exact hr (hcomap_q' ▸ hmem)
    · rintro ⟨x, hx⟩
      obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
      dsimp only at hx ⊢
      have hr : r ∉ q := by
        intro hrq
        apply hx
        have hmk : IsLocalization.mk' R' r m =
            IsLocalization.mk' R' 1 m * algebraMap R R' r := by
          rw [← IsLocalization.mk'_one (M := M) R' r, ← IsLocalization.mk'_mul, one_mul, mul_one]
        rw [hmk]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hrq)
      exact ⟨algebraMap R R' m.1, r, hr, (IsLocalization.mk'_spec' R' r m).symm⟩
  let eLoc_q : Localization.AtPrime q' ≃+* Localization.AtPrime q :=
    (IsLocalization.algEquiv q'.primeCompl (Localization.AtPrime q') (Localization.AtPrime q)).toRingEquiv
  have hq'_ht : q'.height = 2 := by
    have hdim := ringKrullDim_eq_of_ringEquiv eLoc_q
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q',
      IsLocalization.AtPrime.ringKrullDim_eq_height q, hq_ht] at hdim
    exact_mod_cast hdim
  -- Show `q'` is maximal in `R'`: `R' ⧸ q'` embeds into `κ` as an algebraic `K`-algebra, hence is a field.
  let ψ : R' →+* κ := IsLocalization.lift (M := M) (g := algebraMap R κ) (fun m => by
    have hm : m.1 ∉ q := hM_le_q m.2
    have hne : algebraMap R κ m.1 ≠ 0 := by
      rw [← Ideal.algebraMap_quotient_residueField_mk q m.1]
      intro h0
      exact hm (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (R ⧸ q) κ (h0.trans (map_zero _).symm)))
    exact isUnit_iff_ne_zero.mpr hne)
  have hψ_ker : RingHom.ker ψ = q' := by
    ext x
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    dsimp only
    rw [RingHom.mem_ker]
    have hmk : IsLocalization.mk' R' r m =
        IsLocalization.mk' R' 1 m * algebraMap R R' r := by
      rw [← IsLocalization.mk'_one (M := M) R' r, ← IsLocalization.mk'_mul, one_mul, mul_one]
    have hu : IsUnit (IsLocalization.mk' R' 1 m) :=
      isUnit_iff_exists_inv.mpr ⟨algebraMap R R' m.1, by
        rw [← IsLocalization.mk'_one (M := M) R' m.1, ← IsLocalization.mk'_mul, one_mul, mul_one,
          IsLocalization.mk'_self]⟩
    have hψ_mk : ψ (IsLocalization.mk' R' r m) = 0 ↔ algebraMap R κ r = 0 := by
      rw [hmk, map_mul, mul_eq_zero]
      have hψu : ψ (IsLocalization.mk' R' 1 m) ≠ 0 := (hu.map ψ).ne_zero
      simp [hψu, ψ, IsLocalization.lift_eq]
    rw [hψ_mk, hmk, Ideal.unit_mul_mem_iff_mem _ hu]
    have hr_iff : algebraMap R κ r = 0 ↔ r ∈ q := by
      rw [← Ideal.algebraMap_quotient_residueField_mk q r]
      constructor
      · intro h0
        exact Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (R ⧸ q) κ (h0.trans (map_zero _).symm))
      · intro hrq
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hrq, map_zero]
    rw [hr_iff]
    exact ⟨fun hrq => Ideal.mem_map_of_mem _ hrq, fun hmem => hcomap_q' ▸ hmem⟩
  -- Define `K`-algebra structure on `κ` via `K → R' → κ`, and check every `s ∈ S` is algebraic over `K`.
  let : Algebra K κ := (ψ.comp (algebraMap K R')).toAlgebra
  have hKκ_eq : ∀ p : P, algebraMap K κ (algebraMap P K p) = algebraMap R κ p.1 := fun p => by
    change ψ (algebraMap K R' (algebraMap P K p)) = algebraMap R κ p.1
    rw [hKR'_eq p]
    exact IsLocalization.lift_eq _ p.1
  have hψ_alg : ∀ c : K, ψ (algebraMap K R' c) = algebraMap K κ c := fun _ => rfl
  let ψAlg : R' →ₐ[K] κ := { ψ with commutes' := hψ_alg }
  have hS_alg : ∀ s ∈ S, _root_.IsIntegral K (algebraMap R κ s) := by
    intro s hs
    by_cases hsT : s ∈ T₀
    · have hmem : (⟨s, Algebra.subset_adjoin hsT⟩ : P).1 = s := rfl
      rw [← hmem, ← hKκ_eq ⟨s, Algebra.subset_adjoin hsT⟩]
      exact isIntegral_algebraMap
    · have hnot_indep : ¬ AlgebraicIndependent k
          (fun x : (insert s T₀ : Finset R) => algebraMap R κ x.1) := by
        intro hindep
        have hmem : insert s T₀ ∈ valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hs hT₀_sub), hindep⟩
        have hle := hT₀_max (insert s T₀) hmem
        rw [Finset.card_insert_of_notMem hsT] at hle
        omega
      let eOpt : Option T₀ ≃ (insert s T₀ : Finset R) :=
        { toFun := fun o => match o with
            | none => ⟨s, Finset.mem_insert_self s T₀⟩
            | some t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩
          invFun := fun x => if hx : x.1 = s then none else
            some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some t =>
              have hts : t.1 ≠ s := fun h => hsT (h ▸ t.2)
              simp [hts]
          right_inv := fun x => by
            by_cases hx : x.1 = s
            · ext; simp [hx]
            · ext; simp [hx] }
      have hnot_opt : ¬ AlgebraicIndependent k
          (fun o : Option T₀ => algebraMap R κ (eOpt o).1) := fun h =>
        hnot_indep ((algebraicIndependent_equiv eOpt).mp h)
      rw [algebraicIndependent_iff] at hnot_opt
      push Not at hnot_opt
      obtain ⟨F, hF0, hFne⟩ := hnot_opt
      let Fpoly : Polynomial (MvPolynomial T₀ k) := MvPolynomial.optionEquivLeft k T₀ F
      have hFpoly_ne : Fpoly ≠ 0 := fun h => hFne ((MvPolynomial.optionEquivLeft k T₀).injective
        (h.trans (map_zero _).symm))
      let coeffToK : MvPolynomial T₀ k →+* K :=
        (algebraMap P K).comp
          (MvPolynomial.aeval (R := k) (S₁ := P)
            (fun t : T₀ => (⟨t.1, Algebra.subset_adjoin t.2⟩ : P))).toRingHom
      have hcoeff_inj : Function.Injective coeffToK := by
        refine (IsFractionRing.injective P K).comp ?_
        intro G₁ G₂ hG
        have hκ := congrArg ((algebraMap R κ).comp P.val.toRingHom) hG
        have hev : ∀ G : MvPolynomial T₀ k,
            ((algebraMap R κ).comp P.val.toRingHom)
              (MvPolynomial.aeval (R := k) (S₁ := P)
                (fun t : T₀ => (⟨t.1, Algebra.subset_adjoin t.2⟩ : P)) G) =
              MvPolynomial.aeval (R := k) (fun t : T₀ => algebraMap R κ t.1) G := fun G => by
          change (IsScalarTower.toAlgHom k R κ |>.comp P.val)
            (MvPolynomial.aeval (R := k) (S₁ := P)
              (fun t : T₀ => (⟨t.1, Algebra.subset_adjoin t.2⟩ : P)) G) = _
          rw [haeval_comp]
          rfl
        change ((algebraMap R κ).comp P.val.toRingHom)
            (MvPolynomial.aeval (R := k) (S₁ := P) (fun t : T₀ => (⟨t.1, Algebra.subset_adjoin t.2⟩ : P)) G₁) =
          ((algebraMap R κ).comp P.val.toRingHom)
            (MvPolynomial.aeval (R := k) (S₁ := P) (fun t : T₀ => (⟨t.1, Algebra.subset_adjoin t.2⟩ : P)) G₂) at hκ
        rw [hev, hev] at hκ
        exact hT₀_indep hκ
      let pK : Polynomial K := Fpoly.map coeffToK
      have hpK_ne : pK ≠ 0 := by
        intro h0
        exact hFpoly_ne (Polynomial.map_injective coeffToK hcoeff_inj
          (h0.trans (Polynomial.map_zero coeffToK).symm))
      have hpK_root : Polynomial.aeval (algebraMap R κ s) pK = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : ∀ G : MvPolynomial T₀ k,
            (algebraMap K κ) (coeffToK G) =
              MvPolynomial.aeval (R := k) (fun t : T₀ => algebraMap R κ t.1) G := fun G => by
          simp only [coeffToK, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hKκ_eq]
          change (IsScalarTower.toAlgHom k R κ |>.comp P.val)
            (MvPolynomial.aeval (R := k) (S₁ := P)
              (fun t : T₀ => (⟨t.1, Algebra.subset_adjoin t.2⟩ : P)) G) = _
          rw [haeval_comp]
          rfl
        have hF_eval : ∀ G : MvPolynomial (Option T₀) k,
            Polynomial.eval₂ ((algebraMap K κ).comp coeffToK) (algebraMap R κ (eOpt none).1)
                (MvPolynomial.optionEquivLeft k T₀ G) =
              MvPolynomial.aeval (R := k) (fun o : Option T₀ => algebraMap R κ (eOpt o).1) G := by
          intro G
          induction G using MvPolynomial.induction_on with
          | C c =>
            rw [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C, RingHom.comp_apply, hcomp,
              MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          | add p₁ p₂ hp₁ hp₂ =>
            rw [map_add, Polynomial.eval₂_add, map_add, hp₁, hp₂]
          | mul_X p₁ o hp₁ =>
            rw [map_mul, Polynomial.eval₂_mul, map_mul, hp₁]
            congr 1
            cases o with
            | none =>
              rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X, MvPolynomial.aeval_X]
            | some t =>
              rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C, RingHom.comp_apply,
                hcomp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
              rfl
        change Polynomial.eval₂ ((algebraMap K κ).comp coeffToK) (algebraMap R κ (eOpt none).1)
            (MvPolynomial.optionEquivLeft k T₀ F) = 0
        rw [hF_eval F, hF0]
      exact isAlgebraic_iff_isIntegral.mp ⟨pK, hpK_ne, hpK_root⟩
  -- Since `R'` is generated over `K` by `S`, every element of `R' ⧸ q'` is integral over `K`.
  have hq'_max : q'.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hint : Algebra.IsIntegral K (R' ⧸ q') := by
      let fQuot : (R' ⧸ q') →ₐ[K] κ :=
        Ideal.Quotient.liftₐ q' ψAlg fun a ha => by rw [← hψ_ker] at ha; exact ha
      have hfQuot_inj : Function.Injective fQuot := by
        intro x₁ x₂ hx
        obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← hψ_ker, RingHom.mem_ker,
          map_sub, sub_eq_zero]
        exact hx
      refine ⟨fun x => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha_int : _root_.IsIntegral K (fQuot (Ideal.Quotient.mk q' a)) := by
        change _root_.IsIntegral K (ψAlg a)
        have ha_mem : a ∈ Algebra.adjoin K ((S.image (algebraMap R R') : Finset R') : Set R') :=
          hR'_gen ▸ trivial
        have hsub : Algebra.adjoin K ((S.image (algebraMap R R') : Finset R') : Set R') ≤
            Subalgebra.comap ψAlg (integralClosure K κ) := by
          rw [Algebra.adjoin_le_iff]
          intro r hr
          rw [Finset.mem_coe, Finset.mem_image] at hr
          rcases hr with ⟨s, hs, rfl⟩
          change _root_.IsIntegral K (ψ (algebraMap R R' s))
          rw [IsLocalization.lift_eq]
          exact hS_alg s hs
        exact hsub ha_mem
      exact (isIntegral_algHom_iff fQuot hfQuot_inj).mp ha_int
    exact (Algebra.IsIntegral.isField_iff_isField (R := K) (S := R' ⧸ q')
      (algebraMap K (R' ⧸ q')).injective).mp (Field.toIsField K)
  -- Transport along `Localization.AtPrime q' ≃+* Localization.AtPrime q ≃+* X.presheaf.stalk z`.
  have : IsNoetherianRing R' := Algebra.FiniteType.isNoetherianRing K R'
  have : IsIntegrallyClosed (Localization.AtPrime q') :=
    isIntegrallyClosed_of_isLocalization (M := q'.primeCompl) (S := Localization.AtPrime q')
      q'.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 2 (Localization.AtPrime q') := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q', hq'_ht]
    rfl
  let eStalk : Localization.AtPrime q' ≃+* X.presheaf.stalk z :=
    eLoc_q.trans <|
      eSpecStalk.symm.trans <|
        (asIso (gOpen.stalkMap y)).commRingCatIsoToRingEquiv.symm.trans <|
          (X.presheaf.stalkCongr (Inseparable.of_eq hyz)).commRingCatIsoToRingEquiv
  have hNZD : (nonZeroDivisors (Localization.AtPrime q')).map eStalk.toMonoidHom =
      nonZeroDivisors (X.presheaf.stalk z) := by
    ext b
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact fun h => ha (eStalk.injective (h.trans (map_zero eStalk).symm))
    · intro hb
      exact ⟨eStalk.symm b, fun h => hb (by simpa using congrArg eStalk h), eStalk.apply_symm_apply b⟩
  let eFrac : FractionRing (Localization.AtPrime q') ≃+* FractionRing (X.presheaf.stalk z) :=
    IsLocalization.ringEquivOfRingEquiv _ _ eStalk hNZD
  have hcomm_e : ∀ a : Localization.AtPrime q',
      eFrac (algebraMap _ _ a) = algebraMap _ _ (eStalk a) := fun a =>
    IsLocalization.ringEquivOfRingEquiv_eq hNZD a
  have h0 := hdim2 K R' q' hq'_ht
    (Units.map eFrac.symm.toMonoidHom f) (Units.map eFrac.symm.toMonoidHom g)
  have htr := tameSymbolSum_eq_of_ringEquiv eStalk eFrac hcomm_e
    (Units.map eFrac.symm.toMonoidHom f) (Units.map eFrac.symm.toMonoidHom g)
  have hf_eq : Units.map eFrac.toMonoidHom (Units.map eFrac.symm.toMonoidHom f) = f := by
    ext; simp
  have hg_eq : Units.map eFrac.toMonoidHom (Units.map eFrac.symm.toMonoidHom g) = g := by
    ext; simp
  rw [hf_eq, hg_eq, h0] at htr
  exact htr

end HodgeAtoms.Chow.FirstChernCapCommute

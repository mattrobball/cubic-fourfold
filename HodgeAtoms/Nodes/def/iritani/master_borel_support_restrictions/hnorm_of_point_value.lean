module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.Algebra.Polynomial.Coeff
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.singular_cohomology_is_zero
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of

public noncomputable section

open CategoryTheory
open scoped ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- If the pure-degree expansion coefficients `u i` of a Borel class `U` on a path-connected
trivial-action space restrict at one point to give `(-λ)^r`, then the degree-zero coefficient
`u 0` is `1`. -/
theorem hnorm_of_point_value
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (htriv : ∀ (t : ℂˣ) (x : Z), t • x = x)
    [PathConnectedSpace Z]
    (r : ℕ) (u : Fin (r + 1) → OrdinaryCohomologyRing Z ℂ)
    (hdeg : ∀ i : Fin (r + 1),
      ∃ α : (TopCat.of Z).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
        u i = DirectSum.of (fun k : ℕ => ((TopCat.of Z).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α)
    (U : BorelCohomologyRing Z ℂ)
    (hU : U = ∑ i : Fin (r + 1),
      ordinaryToBorelCohomology Z htriv (u i) *
        (-borelLambda Z ℂ) ^ (r - i.val))
    (z : Z)
    (hpt : borelCohomologyRingPullback (R := ℂ)
      (ContinuousMap.const PUnit.{1} z)
      (fun (t : ℂˣ) (p : PUnit.{1}) => by
        change z = t • z
        exact (htriv t z).symm)
      U =
      (-borelLambda PUnit.{1} ℂ) ^ r) :
    u 0 = 1 := by
  classical
  let P := PUnit.{1}
  let pt : C(P, Z) := ContinuousMap.const P z
  have hpteq : ∀ (t : ℂˣ) (p : P), pt (t • p) = t • pt p := by
    intro t p
    change z = t • z
    exact (htriv t z).symm
  have htrivP : ∀ (t : ℂˣ) (p : P), t • p = p := fun _ _ => Subsingleton.elim _ _
  have hpt' : borelCohomologyRingPullback (R := ℂ) pt hpteq U =
      (-borelLambda P ℂ) ^ r := by
    change borelCohomologyRingPullback (R := ℂ) (ContinuousMap.const PUnit.{1} z) hpteq U =
      (-borelLambda PUnit.{1} ℂ) ^ r
    convert hpt using 2
  -- Pull the expansion to the point.
  have hpull := congrArg (borelCohomologyRingPullback (R := ℂ) pt hpteq) hU
  rw [hpt'] at hpull
  simp only [map_sum, map_mul, map_pow, map_neg] at hpull
  rw [borelCohomologyRingPullback_lambda pt hpteq] at hpull
  -- Positive-degree coefficients vanish at the point.
  have hvanish : ∀ i : Fin (r + 1), i ≠ 0 →
      borelCohomologyRingPullback (R := ℂ) pt hpteq
        (ordinaryToBorelCohomology Z htriv (u i)) = 0 := by
    intro i hi
    rw [borelCohomologyRingPullback_ordinaryToBorel htrivP htriv pt hpteq (u i)]
    have hzeroOrd : ordinaryCohomologyPullback ℂ pt (u i) = 0 := by
      obtain ⟨α, hα⟩ := hdeg i
      rw [hα, masterBorelSupportGysin_ordinaryCohomologyPullback_of pt (2 * i.val) α]
      have hvalne : i.val ≠ 0 := by
        intro h0
        exact hi (Fin.ext (by simpa using h0))
      have hne : 2 * i.val ≠ 0 := by omega
      have hsub : Subsingleton ((TopCat.of P).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val)) :=
        ModuleCat.subsingleton_of_isZero
          (singularCohomology_isZero_of_subsingleton P hne)
      have hsm : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom pt) (2 * i.val)).hom α = 0 :=
        Subsingleton.elim _ _
      rw [hsm, map_zero]
    rw [hzeroOrd, map_zero]
  have hpull' : (∑ i : Fin (r + 1),
      borelCohomologyRingPullback (R := ℂ) pt hpteq
        (ordinaryToBorelCohomology Z htriv (u i)) *
        (-borelLambda P ℂ) ^ (r - i.val)) =
      (-borelLambda P ℂ) ^ r := hpull.symm
  -- Extract the `i = 0` term.
  have hsum0 : (∑ i : Fin (r + 1),
      borelCohomologyRingPullback (R := ℂ) pt hpteq
        (ordinaryToBorelCohomology Z htriv (u i)) *
        (-borelLambda P ℂ) ^ (r - i.val)) =
      borelCohomologyRingPullback (R := ℂ) pt hpteq
        (ordinaryToBorelCohomology Z htriv (u 0)) *
        (-borelLambda P ℂ) ^ r := by
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, Nat.sub_zero]
    · intro i hi hne
      rw [hvanish i hne, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hpull0 : borelCohomologyRingPullback (R := ℂ) pt hpteq
        (ordinaryToBorelCohomology Z htriv (u 0)) *
      (-borelLambda P ℂ) ^ r = (-borelLambda P ℂ) ^ r := by
    rw [← hsum0]
    exact hpull'
  -- The constant part at the point is a degree-zero class; work in the polynomial ring.
  obtain ⟨α0, hα0⟩ : ∃ α : (TopCat.of Z).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0,
      u 0 = DirectSum.of (fun k : ℕ => ((TopCat.of Z).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 0 α := by
    obtain ⟨α, hα⟩ := hdeg 0
    refine ⟨α, ?_⟩
    convert hα using 2
    rfl
  let OP : ℕ → Type := fun k => ((TopCat.of P).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let OZ : ℕ → Type := fun k => ((TopCat.of Z).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let a : OrdinaryCohomologyRing P ℂ :=
    DirectSum.of OP 0 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom pt) 0).hom α0)
  have hord0 : ordinaryCohomologyPullback ℂ pt (u 0) = a := by
    rw [hα0, masterBorelSupportGysin_ordinaryCohomologyPullback_of pt 0 α0]
  have hpull_a : ordinaryToBorelCohomology P htrivP a *
      (-borelLambda P ℂ) ^ r = (-borelLambda P ℂ) ^ r := by
    rw [← hord0]
    rw [borelCohomologyRingPullback_ordinaryToBorel htrivP htriv pt hpteq (u 0)] at hpull0
    exact hpull0
  let e := borelTrivialActionPolynomialEquiv P htrivP
  have heC : ∀ b : OrdinaryCohomologyRing P ℂ,
      e (Polynomial.C b) = ordinaryToBorelCohomology P htrivP b :=
    (borelTrivialActionPolynomialEquiv_spec P htrivP).1
  have heX : e Polynomial.X = borelLambda P ℂ :=
    (borelTrivialActionPolynomialEquiv_spec P htrivP).2
  let c : BorelCohomologyRing P ℂ :=
    algebraMap ℂ (BorelCohomologyRing P ℂ) ((-1 : ℂ) ^ r)
  have hc2 : c * c = 1 := by
    rw [show c = algebraMap ℂ (BorelCohomologyRing P ℂ) ((-1 : ℂ) ^ r) from rfl,
      ← map_mul]
    have hsq : ((-1 : ℂ) ^ r) * ((-1 : ℂ) ^ r) = 1 := by
      rcases neg_one_pow_eq_or (R := ℂ) r with h | h <;> simp [h]
    rw [hsq, map_one]
  have hnegpow : (-borelLambda P ℂ) ^ r = c * borelLambda P ℂ ^ r := by
    rw [neg_pow]
    congr 1
    have h1 : (-1 : BorelCohomologyRing P ℂ) =
        algebraMap ℂ (BorelCohomologyRing P ℂ) (-1) := by
      rw [map_neg, map_one]
    rw [h1, ← map_pow]
  let A := ordinaryToBorelCohomology P htrivP a
  let L := borelLambda P ℂ ^ r
  have hL : A * L = L := by
    have h := hpull_a
    rw [hnegpow] at h
    change A * (c * L) = c * L at h
    have h2 := congrArg (fun x => c * x) h
    have hcL : c * (c * L) = L := by
      rw [← mul_assoc, hc2, one_mul]
    have hcA : c * (A * (c * L)) = A * L := by
      calc c * (A * (c * L))
          = c * ((A * c) * L) := by rw [mul_assoc A c L]
        _ = c * ((c * A) * L) := by
          have hcomm : A * c = c * A := by
            change A * algebraMap ℂ (BorelCohomologyRing P ℂ) ((-1 : ℂ) ^ r) =
              algebraMap ℂ (BorelCohomologyRing P ℂ) ((-1 : ℂ) ^ r) * A
            exact (Algebra.commutes ((-1 : ℂ) ^ r) A).symm
          rw [hcomm]
        _ = (c * (c * A)) * L := by exact (mul_assoc c (c * A) L).symm
        _ = ((c * c) * A) * L := by
          exact congrArg (fun x => x * L) (mul_assoc c c A).symm
        _ = (1 * A) * L := by rw [hc2]
        _ = A * L := by rw [one_mul]
    rw [hcA, hcL] at h2
    exact h2
  have hpoly : Polynomial.C a * Polynomial.X ^ r = Polynomial.X ^ r := by
    apply e.injective
    rw [map_mul, map_pow, heC, heX]
    exact hL
  have ha1 : a = 1 := by
    have hcoeff := congrArg (fun q : Polynomial (OrdinaryCohomologyRing P ℂ) =>
      q.coeff r) hpoly
    simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow] using hcoeff
  have hmap_pt : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom pt) 0).hom α0 =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of P) := by
    apply DirectSum.of_injective (β := OP) (i := 0)
    have h : DirectSum.of OP 0 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom pt) 0).hom α0) = 1 := ha1
    rw [masterBorelSupportGysin_one_ordinaryCohomologyRing P] at h
    exact h
  have hαz : TauCeti.singularCohomologyZeroEval z α0 = 1 := by
    have hnat := TauCeti.singularCohomologyZeroEval_naturality
      (TopCat.ofHom pt) PUnit.unit α0
    have hLHS : (ConcreteCategory.hom (TopCat.singularCohomologyMap
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom pt) 0)) α0 =
        TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of P) := by
      simpa using hmap_pt
    have hnat_z : TauCeti.singularCohomologyZeroEval PUnit.unit
        ((ConcreteCategory.hom (TopCat.singularCohomologyMap
          (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom pt) 0)) α0) =
        TauCeti.singularCohomologyZeroEval z α0 := by
      have h0 : (ConcreteCategory.hom (TopCat.ofHom pt)) PUnit.unit = z := rfl
      rw [h0] at hnat
      exact hnat
    have hstep : TauCeti.singularCohomologyZeroEval PUnit.unit
        ((ConcreteCategory.hom (TopCat.singularCohomologyMap
          (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom pt) 0)) α0) = 1 := by
      rw [hLHS, TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne]
    exact hnat_z.symm.trans hstep
  have hαunit : α0 = TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z) := by
    have h := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne z α0
    rw [hαz, one_smul] at h
    exact h
  rw [hα0, hαunit, ← masterBorelSupportGysin_one_ordinaryCohomologyRing Z]

end HodgeAtoms

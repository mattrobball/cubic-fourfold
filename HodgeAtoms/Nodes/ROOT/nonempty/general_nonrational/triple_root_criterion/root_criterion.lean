module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.star_condition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.root_criterion.split_monic_divides_power
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open Polynomial

/-- For monic polynomials over a domain containing `ℚ`, condition (★) is equivalent
 to every root of `g` in the algebraic closure of the fraction field being a
 triple root of `f`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_criterion.root_criterion"]
theorem HodgeAtoms.triple_root_criterion
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (_hm : 0 < g.natDegree) :
    let K := AlgebraicClosure (FractionRing R)
    let ψ : R →+* K := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
    (g ∣ f ^ g.natDegree ∧ g ∣ (derivative f) ^ g.natDegree ∧
      g ∣ (derivative (derivative f)) ^ g.natDegree) ↔
      ∀ a : K, (g.map ψ).IsRoot a → 3 ≤ (f.map ψ).rootMultiplicity a := by
  let K := AlgebraicClosure (FractionRing R)
  let ψ : R →+* K := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  change (g ∣ f ^ g.natDegree ∧ g ∣ (derivative f) ^ g.natDegree ∧
      g ∣ (derivative (derivative f)) ^ g.natDegree) ↔
      ∀ a : K, (g.map ψ).IsRoot a → 3 ≤ (f.map ψ).rootMultiplicity a
  have : CharZero R := algebraRat.charZero R
  have : CharZero (FractionRing R) := IsFractionRing.charZero_of_isFractionRing (R := R)
  have hinjFracK : Function.Injective (algebraMap (FractionRing R) K) := by
    intro x y hxy
    by_contra hne
    have hmap : algebraMap (FractionRing R) K (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hu : IsUnit (x - y) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hu' : IsUnit (algebraMap (FractionRing R) K (x - y)) :=
      hu.map (algebraMap (FractionRing R) K)
    rw [hmap] at hu'
    exact not_isUnit_zero hu'
  have hinj : Function.Injective ψ :=
    hinjFracK.comp (IsFractionRing.injective R (FractionRing R))
  have : CharZero K :=
    charZero_of_injective_algebraMap (R := FractionRing R) hinjFracK
  have hgk : (g.map ψ).Monic := hg.map ψ
  have hfk : (f.map ψ).Monic := hf.map ψ
  have hfn : f.map ψ ≠ 0 := hfk.ne_zero
  have hdeg : (g.map ψ).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective hinj _
  have hsplit (H : K[X]) :
      g.map ψ ∣ H ^ (g.map ψ).natDegree ↔
        ∀ a : K, (g.map ψ).IsRoot a → H.IsRoot a :=
    HodgeAtoms.split_monic_divides_power hgk rfl
  constructor
  · intro h
    have hstar : HodgeAtoms.StarCondition f g hf hg := h
    change g ∣ f ^ g.natDegree ∧ g ∣ (derivative f) ^ g.natDegree ∧
      g ∣ (derivative (derivative f)) ^ g.natDegree at hstar
    obtain ⟨h0, h1, h2⟩ := hstar
    have d0 : g.map ψ ∣ (f.map ψ) ^ (g.map ψ).natDegree := by
      rw [hdeg, ← Polynomial.map_pow]
      exact Polynomial.map_dvd ψ h0
    have d1 : g.map ψ ∣ derivative (f.map ψ) ^ (g.map ψ).natDegree := by
      rw [hdeg, derivative_map, ← Polynomial.map_pow]
      exact Polynomial.map_dvd ψ h1
    have d2 : g.map ψ ∣ derivative (derivative (f.map ψ)) ^ (g.map ψ).natDegree := by
      rw [hdeg, derivative_map, derivative_map, ← Polynomial.map_pow]
      exact Polynomial.map_dvd ψ h2
    intro a ha
    have hv : (f.map ψ).eval a = 0 ∧
        (derivative (f.map ψ)).eval a = 0 ∧
        (derivative (derivative (f.map ψ))).eval a = 0 :=
      ⟨(hsplit _).mp d0 a ha, (hsplit _).mp d1 a ha, (hsplit _).mp d2 a ha⟩
    exact (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (t := a) (n := 2) hfn).2
      (by
        intro m hm
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simpa [Polynomial.IsRoot] using hv.1
        · simpa [Polynomial.IsRoot, Function.iterate_succ_apply] using hv.2.1
        · simpa [Polynomial.IsRoot, Function.iterate_succ_apply] using hv.2.2)
  · intro hroot
    have hvanish (a : K) (ha : (g.map ψ).IsRoot a) :
        (f.map ψ).eval a = 0 ∧
        (derivative (f.map ψ)).eval a = 0 ∧
        (derivative (derivative (f.map ψ))).eval a = 0 := by
      have h' := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative
        (t := a) (n := 2) hfn).1 (hroot a ha)
      refine ⟨?_, ?_, ?_⟩
      · simpa [Polynomial.IsRoot] using h' 0 (by omega)
      · simpa [Polynomial.IsRoot, Function.iterate_succ_apply] using h' 1 (by omega)
      · simpa [Polynomial.IsRoot, Function.iterate_succ_apply] using h' 2 (by omega)
    have d0 : g.map ψ ∣ (f.map ψ) ^ (g.map ψ).natDegree :=
      (hsplit _).2 (fun a ha => (hvanish a ha).1)
    have d1 : g.map ψ ∣ derivative (f.map ψ) ^ (g.map ψ).natDegree :=
      (hsplit _).2 (fun a ha => (hvanish a ha).2.1)
    have d2 : g.map ψ ∣ derivative (derivative (f.map ψ)) ^ (g.map ψ).natDegree :=
      (hsplit _).2 (fun a ha => (hvanish a ha).2.2)
    rw [hdeg] at d0 d1 d2
    refine ⟨(Polynomial.map_dvd_map ψ hinj hg).1 ?_, (Polynomial.map_dvd_map ψ hinj hg).1 ?_,
      (Polynomial.map_dvd_map ψ hinj hg).1 ?_⟩
    · rw [Polynomial.map_pow]
      exact d0
    · rw [Polynomial.map_pow, ← derivative_map]
      exact d1
    · rw [Polynomial.map_pow, ← derivative_map, ← derivative_map]
      exact d2

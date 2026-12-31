module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Coprime factors preserve root multiplicity
-/

@[expose] public section

open Polynomial

/-- A nonzero resultant prevents common roots over the algebraic closure of the fraction
field, and multiplication by the second polynomial preserves multiplicities at roots of the
first. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_descent.base_factor_multiplicity.resultant_coprime_multiplicity"]
theorem HodgeAtoms.resultant_coprime_multiplicity
    {R : Type*} [CommRing R] [IsDomain R]
    (f g h : R[X]) (hf : f ≠ 0) (hg : g.Monic) (hh : h.Monic)
    (hres : Polynomial.resultant g h ≠ 0) :
    (∀ α : AlgebraicClosure (FractionRing R),
      Polynomial.eval α (g.map
        ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
          (algebraMap R (FractionRing R)))) ≠ 0 ∨
      Polynomial.eval α (h.map
        ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
          (algebraMap R (FractionRing R)))) ≠ 0) ∧
    (∀ α : AlgebraicClosure (FractionRing R),
      Polynomial.eval α (g.map
        ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
          (algebraMap R (FractionRing R)))) = 0 →
      Polynomial.eval α (h.map
        ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
          (algebraMap R (FractionRing R)))) ≠ 0 ∧
      Polynomial.rootMultiplicity α ((f * h).map
        ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
          (algebraMap R (FractionRing R)))) =
      Polynomial.rootMultiplicity α (f.map
        ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
          (algebraMap R (FractionRing R))))) := by
  let φ : R →+* AlgebraicClosure (FractionRing R) :=
    (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
      (algebraMap R (FractionRing R))
  have hφ : Function.Injective φ := by
    intro x y hxy
    exact ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp
      (IsFractionRing.injective R (FractionRing R))) hxy
  have hgm : g.map φ ≠ 0 := Polynomial.map_monic_ne_zero hg
  have hhm : h.map φ ≠ 0 := Polynomial.map_monic_ne_zero hh
  have hres' : Polynomial.resultant (g.map φ) (h.map φ) ≠ 0 := by
    intro hz
    apply hres
    have hm : φ (Polynomial.resultant g h) = 0 := by
      simpa only [Polynomial.resultant_map_map, Polynomial.natDegree_map_eq_of_injective hφ,
        map_zero] using hz
    exact hφ (by simpa [map_zero] using hm)
  have hcop : IsCoprime (g.map φ) (h.map φ) := by
    by_contra hc
    have hz : Polynomial.resultant (g.map φ) (h.map φ) = 0 :=
      (Polynomial.resultant_eq_zero_iff).2 ⟨Or.inl hgm, hc⟩
    exact hres' hz
  constructor
  · intro α
    have hne := Polynomial.aeval_ne_zero_of_isCoprime hcop α
    change Polynomial.eval α (g.map φ) ≠ 0 ∨ Polynomial.eval α (h.map φ) ≠ 0 at hne
    exact hne
  · intro α hα
    have hha : Polynomial.eval α (h.map φ) ≠ 0 := by
      have hne := Polynomial.aeval_ne_zero_of_isCoprime hcop α
      change Polynomial.eval α (g.map φ) ≠ 0 ∨ Polynomial.eval α (h.map φ) ≠ 0 at hne
      rcases hne with hgne | hhne
      · exact False.elim (hgne hα)
      · exact hhne
    refine ⟨hha, ?_⟩
    rw [Polynomial.map_mul]
    rw [Polynomial.rootMultiplicity_mul]
    · have hnot : ¬ Polynomial.IsRoot (h.map φ) α := by
        simpa only [Polynomial.IsRoot.def] using hha
      rw [Polynomial.rootMultiplicity_eq_zero hnot]
      simp
    · exact mul_ne_zero (fun h0 => hf (Polynomial.map_injective φ hφ (by simpa using h0))) hhm

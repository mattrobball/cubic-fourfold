module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.star_condition
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Monic

/-!
A coefficient ring homomorphism preserves monicity and condition (★).
-/

public section

open Polynomial

/-- Let `ψ : R →+* R'` be a ring homomorphism and let `f, g` be monic.
The coefficientwise images `f.map ψ` and `g.map ψ` are monic. If `(f, g)`
satisfies condition (★), then so does the image pair: with `m` the
`natDegree` of `g` and `m'` the `natDegree` of `g.map ψ`, the three
divisibilities `g ∣ f ^ m`, `g ∣ (derivative f) ^ m` and
`g ∣ (derivative (derivative f)) ^ m` transport to the same three
divisibilities for `f.map ψ` and `g.map ψ` with exponent `m'`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom"]
theorem HodgeAtoms.StarCondition.coefficient_hom
    {R R' : Type*} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f.map ψ).Monic ∧ (g.map ψ).Monic ∧
      (StarCondition f g hf hg →
        StarCondition (f.map ψ) (g.map ψ) (Monic.map ψ hf) (Monic.map ψ hg)) := by
  refine ⟨Monic.map ψ hf, Monic.map ψ hg, fun h => ?_⟩
  -- Degree of a monic polynomial is preserved except when the target ring is
  -- trivial, in which case `R'[X]` has one element and every divisibility holds.
  rcases subsingleton_or_nontrivial R' with hR' | hR'
  · have : Subsingleton R' := hR'
    unfold StarCondition
    have dvd_all (a b : R'[X]) : a ∣ b := ⟨1, Subsingleton.elim _ _⟩
    exact ⟨dvd_all _ _, dvd_all _ _, dvd_all _ _⟩
  · have : Nontrivial R' := hR'
    unfold StarCondition at h ⊢
    rcases h with ⟨hfm, hdm, hddm⟩
    have hdeg : (g.map ψ).natDegree = g.natDegree := hg.natDegree_map ψ
    refine ⟨?_, ?_, ?_⟩
    · rw [hdeg, ← Polynomial.map_pow]
      exact Polynomial.map_dvd ψ hfm
    · rw [derivative_map, hdeg, ← Polynomial.map_pow]
      exact Polynomial.map_dvd ψ hdm
    · rw [derivative_map, derivative_map, hdeg, ← Polynomial.map_pow]
      exact Polynomial.map_dvd ψ hddm

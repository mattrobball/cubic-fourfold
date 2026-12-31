module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
Degree of a monic polynomial, and the sized Sylvester resultant, are preserved
by a coefficientwise ring homomorphism into a nontrivial commutative ring.
-/

public section

open Polynomial

/-- Let `R` and `S` be commutative rings, with `S` nontrivial, and let
`φ : R →+* S` be a ring homomorphism. For monic `f, g : R[X]`, the coefficientwise
images have the same `natDegree` as `f` and `g`, and `φ` sends the resultant of
`f` and `g` at sizes `f.natDegree`, `g.natDegree` to the resultant of the images
at sizes `(f.map φ).natDegree`, `(g.map φ).natDegree`. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.resultant_monic_map"]
theorem HodgeAtoms.resultant_monic_map
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f.map φ).natDegree = f.natDegree ∧
      (g.map φ).natDegree = g.natDegree ∧
        φ (resultant f g (m := f.natDegree) (n := g.natDegree)) =
          resultant (f.map φ) (g.map φ)
            (m := (f.map φ).natDegree) (n := (g.map φ).natDegree) := by
  have hfdeg : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  have hgdeg : (g.map φ).natDegree = g.natDegree := hg.natDegree_map φ
  refine ⟨hfdeg, hgdeg, ?_⟩
  rw [hfdeg, hgdeg]
  exact (resultant_map_map (f := f) (g := g) (m := f.natDegree) (n := g.natDegree)
    (φ := φ)).symm

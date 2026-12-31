module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.weight_coaction
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Nilpotent

public noncomputable section

open Polynomial

universe u v

namespace HodgeAtoms

variable {ι : Type v} {n : Type*} [Fintype n] [DecidableEq n]
  {R S : Type u} [CommRing R] [CommRing S]

/-- A square matrix over the coordinate ring of a split torus is group-like when it is a
homomorphism from the torus to matrices: its coefficients at distinct characters are
orthogonal idempotents, and its value at the unit is the identity matrix. -/
structure IsTorusMatrix (m : Matrix n n (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)))) :
    Prop where
  /-- The coefficient at a character is idempotent. -/
  idem : ∀ g, m.map (fun x => x.coeff g) * m.map (fun x => x.coeff g) =
    m.map fun x => x.coeff g
  /-- Coefficients at distinct characters are orthogonal. -/
  orth : ∀ g h, g ≠ h → m.map (fun x => x.coeff g) * m.map (fun x => x.coeff h) = 0
  /-- The value at the unit is the identity. -/
  unit : m.map (MonoidAlgebra.augmentation R (Multiplicative (ι →₀ ℤ))) = 1

/-- An idempotent matrix whose entries all lie in every prime ideal is zero. -/
theorem idempotentMatrix_eq_zero (e : Matrix n n R) (he : e * e = e)
    (h : ∀ (P : Ideal R) [P.IsPrime] i j, e i j ∈ P) : e = 0 := by
  classical
  let J : Ideal R := Ideal.span (Set.range fun x : n × n => e x.1 x.2)
  have hJ : IsNilpotent J := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical
      ⟨Finset.univ.image fun x : n × n => e x.1 x.2, by simp [J]⟩).mpr ?_
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact nilpotent_iff_mem_prime.mpr fun P hP => h P x.1 x.2
  obtain ⟨k, hk⟩ := hJ
  have key (l : ℕ) (i j : n) : e i j ∈ J ^ l := by
    induction l generalizing i j with
    | zero => simp
    | succ l ih =>
      rw [← he, Matrix.mul_apply, pow_succ]
      exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (ih i a)
        (Ideal.subset_span ⟨(a, j), rfl⟩)
  ext i j
  simpa [hk] using key k i j

/-- Group-like matrices whose entries satisfy given monic equations over the torus involve
only characters in one finite set, for all coefficient rings. -/
theorem torusMatrix_support_bound [Finite ι]
    (p : n → n → Polynomial (MonoidAlgebra R (Multiplicative (ι →₀ ℤ))))
    (hp : ∀ i j, (p i j).Monic) :
    ∃ W : Finset (Multiplicative (ι →₀ ℤ)), ∀ (S : Type u) [CommRing S] (φ : R →+* S)
      (m : Matrix n n (MonoidAlgebra S (Multiplicative (ι →₀ ℤ)))), IsTorusMatrix m →
      (∀ i j, (p i j).eval₂ (MonoidAlgebra.mapRingHom _ φ) (m i j) = 0) →
      ∀ i j, (m i j).coeff.support ⊆ W := by
  classical
  choose W hW using fun i j => torusRoot_support_bound (p i j) (hp i j)
  refine ⟨Finset.univ.sup fun x : n × n => W x.1 x.2, ?_⟩
  intro S _ φ m hm h0
  have key (g) (hg : g ∉ Finset.univ.sup fun x : n × n => W x.1 x.2) :
      m.map (fun x => x.coeff g) = 0 := by
    refine idempotentMatrix_eq_zero _ (hm.idem g) fun P hP i j => ?_
    by_contra hcon
    refine hg (Finset.mem_sup.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩)
    refine hW i j (S ⧸ P) ((Ideal.Quotient.mk P).comp φ)
      (MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk P) (m i j)) ?_ ?_
    · have hc : MonoidAlgebra.mapRingHom (Multiplicative (ι →₀ ℤ)) ((Ideal.Quotient.mk P).comp φ) =
          (MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk P)).comp
            (MonoidAlgebra.mapRingHom _ φ) := by
        refine RingHom.ext fun x => MonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
        simp [MonoidAlgebra.coeff_mapRingHom]
      rw [hc, ← Polynomial.hom_eval₂, h0, map_zero]
    · rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mapRingHom]
      exact fun h => hcon (Ideal.Quotient.eq_zero_iff_mem.mp h)
  intro i j g hg
  by_contra hcon
  exact (Finsupp.mem_support_iff.mp hg) (congrFun (congrFun (key g hcon) i) j)

/-- Group-like matrices are stable under a change of the coefficient ring. -/
theorem IsTorusMatrix.map {m : Matrix n n (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)))}
    (hm : IsTorusMatrix m) (φ : R →+* S) :
    IsTorusMatrix (m.map (MonoidAlgebra.mapRingHom (Multiplicative (ι →₀ ℤ)) φ)) := by
  have hc (g : Multiplicative (ι →₀ ℤ)) :
      (m.map (MonoidAlgebra.mapRingHom _ φ)).map (fun x => x.coeff g) =
        (m.map fun x => x.coeff g).map φ := by
    ext i j
    simp [MonoidAlgebra.coeff_mapRingHom]
  refine ⟨fun g => ?_, fun g h hgh => ?_, ?_⟩
  · rw [hc, ← Matrix.map_mul, hm.idem]
  · rw [hc, hc, ← Matrix.map_mul, hm.orth g h hgh]
    ext i j; simp
  · have : (m.map (MonoidAlgebra.mapRingHom _ φ)).map
        (MonoidAlgebra.augmentation S (Multiplicative (ι →₀ ℤ))) =
          (m.map (MonoidAlgebra.augmentation R _)).map φ := by
      ext i j
      exact MonoidAlgebra.augmentation_mapRingHom _ φ (m i j)
    rw [this, hm.unit, Matrix.map_one _ φ.map_zero φ.map_one]

/-- Being group-like can be tested after a jointly injective family of changes of the
coefficient ring. -/
theorem isTorusMatrix_of_family {κ : Type*} {B : κ → Type u} [∀ k, CommRing (B k)]
    (φ : ∀ k, R →+* B k) (hφ : ∀ x, (∀ k, φ k x = 0) → x = 0)
    (m : Matrix n n (MonoidAlgebra R (Multiplicative (ι →₀ ℤ))))
    (hm : ∀ k, IsTorusMatrix (m.map (MonoidAlgebra.mapRingHom (Multiplicative (ι →₀ ℤ)) (φ k)))) :
    IsTorusMatrix m := by
  have inj (a b : Matrix n n R) (h : ∀ k, a.map (φ k) = b.map (φ k)) : a = b := by
    ext i j
    refine sub_eq_zero.mp (hφ _ fun k => ?_)
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun (h k) i) j
  have hc (k) (g : Multiplicative (ι →₀ ℤ)) :
      (m.map fun x => x.coeff g).map (φ k) =
        (m.map (MonoidAlgebra.mapRingHom _ (φ k))).map (fun x => x.coeff g) := by
    ext i j
    simp [MonoidAlgebra.coeff_mapRingHom]
  refine ⟨fun g => inj _ _ fun k => ?_, fun g h hgh => inj _ _ fun k => ?_,
    inj _ _ fun k => ?_⟩
  · rw [Matrix.map_mul, hc, (hm k).idem]
  · rw [Matrix.map_mul, hc, hc, (hm k).orth g h hgh]
    ext i j; simp
  · have : (m.map (MonoidAlgebra.augmentation R _)).map (φ k) =
        (m.map (MonoidAlgebra.mapRingHom _ (φ k))).map
          (MonoidAlgebra.augmentation (B k) (Multiplicative (ι →₀ ℤ))) := by
      ext i j
      exact (MonoidAlgebra.augmentation_mapRingHom _ (φ k) (m i j)).symm
    rw [this, (hm k).unit, Matrix.map_one _ (φ k).map_zero (φ k).map_one]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.polynomial_idempotent
public import Mathlib.Algebra.Ring.Equiv

public section

namespace HodgeAtoms

universe u

/-- Any family of ring automorphisms `b_i : B ≃+* B`, indexed by ring homomorphisms
`i : A →+* B` and natural with respect to `A`-algebra homomorphisms, is the identity. -/
theorem natural_ring_auto_eq_id {A : Type u} [CommRing A]
    (b : ∀ {B : Type u} [CommRing B], (A →+* B) → (B ≃+* B))
    (hnat : ∀ {B C : Type u} [CommRing B] [CommRing C]
      (i : A →+* B) (j : A →+* C) (f : B →+* C),
      f.comp i = j → ∀ x : B, f (b i x) = b j (f x))
    {B : Type u} [CommRing B] (i : A →+* B) :
    b i = RingEquiv.refl B := by
  let p : Polynomial A := b Polynomial.C Polynomial.X
  let q : Polynomial A := (b Polynomial.C).symm Polynomial.X
  have hnat_symm : ∀ {B C : Type u} [CommRing B] [CommRing C]
      (i : A →+* B) (j : A →+* C) (f : B →+* C),
      f.comp i = j → ∀ x : B, f ((b i).symm x) = (b j).symm (f x) := by
    intro B C _ _ i j f hcomp x
    apply (b j).injective
    rw [RingEquiv.apply_symm_apply, ← hnat i j f hcomp ((b i).symm x),
      RingEquiv.apply_symm_apply]
  have hb_eval : ∀ {B : Type u} [CommRing B] (i : A →+* B) (x : B),
      b i x = p.eval₂ i x := by
    intro B _ i x
    have hcomp : (Polynomial.eval₂RingHom i x).comp Polynomial.C = i := by
      ext a
      simp
    have h := hnat Polynomial.C i (Polynomial.eval₂RingHom i x) hcomp Polynomial.X
    simpa [p] using h.symm
  have hsymm_eval : ∀ {B : Type u} [CommRing B] (i : A →+* B) (x : B),
      (b i).symm x = q.eval₂ i x := by
    intro B _ i x
    have hcomp : (Polynomial.eval₂RingHom i x).comp Polynomial.C = i := by
      ext a
      simp
    have h := hnat_symm Polynomial.C i (Polynomial.eval₂RingHom i x) hcomp Polynomial.X
    simpa [q] using h.symm
  have hp_mul : p.eval₂ (Polynomial.C.comp Polynomial.C)
      (Polynomial.C Polynomial.X * Polynomial.X) =
      Polynomial.C p * p.map Polynomial.C := by
    have hmul := map_mul (b (Polynomial.C.comp Polynomial.C))
      (Polynomial.C Polynomial.X) Polynomial.X
    rw [hb_eval, hb_eval, hb_eval] at hmul
    have h1 : p.eval₂ (Polynomial.C.comp Polynomial.C) (Polynomial.C Polynomial.X) =
        Polynomial.C p := by
      rw [← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
    have h2 : p.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X =
        p.map Polynomial.C := rfl
    rw [h1, h2] at hmul
    exact hmul
  have hq0 : q.coeff 0 = 0 := by
    have h0 := map_zero (b (RingHom.id A)).symm
    rw [hsymm_eval] at h0
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  have hpq : p.comp q = Polynomial.X := by
    have h := (b Polynomial.C).apply_symm_apply Polynomial.X
    change b Polynomial.C q = Polynomial.X at h
    rw [hb_eval] at h
    exact h
  have hp : p = Polynomial.X := polynomial_eq_X_of_mul_comp hp_mul hq0 hpq
  ext x
  rw [hb_eval, hp, Polynomial.eval₂_X]
  rfl

end HodgeAtoms

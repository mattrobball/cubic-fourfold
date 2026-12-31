module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_polynomial_change
import Mathlib.Basic.Finite.Sum

public section
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Smooth simultaneous comparisons persist after independent stabilizations.
The polynomial coordinates of the common ring are the two families of symbols. -/
theorem regularSpecialization_smoothStabilizedPair
    {R S H σ τ : Type} [CommRing R] [CommRing S] [CommRing H] [Finite σ] [Finite τ]
    (I J : Ideal R) (K L : Ideal S) (M N : Ideal H)
    (φ : doubleExtRees I J →+* doubleExtRees M N)
    (ψ : doubleExtRees K L →+* doubleExtRees M N)
    (sm : Smooth (Spec.map (CommRingCat.ofHom φ)))
    (sn : Smooth (Spec.map (CommRingCat.ofHom ψ)))
    (hu : φ (u I J) = ψ (u K L)) (hv : φ (v I J) = ψ (v K L))
    (A B : Ideal (MvPolynomial σ R)) (E G : Ideal (MvPolynomial τ S))
    (hA : I.map C = A) (hB : J.map C ⊔ Ideal.span (Set.range X) = B)
    (hE : K.map C = E) (hG : L.map C ⊔ Ideal.span (Set.range X) = G) :
    let P := MvPolynomial (σ ⊕ τ) (doubleExtRees M N)
    ∃ (a : doubleExtRees I J →+* doubleExtRees A B)
      (b : doubleExtRees K L →+* doubleExtRees E G)
      (f : doubleExtRees A B →+* P) (g : doubleExtRees E G →+* P),
      (∀ z d, (a z).val.coeff d = C (z.val.coeff d)) ∧
      (∀ z d, (b z).val.coeff d = C (z.val.coeff d)) ∧
      Smooth (Spec.map (@CommRingCat.ofHom (doubleExtRees A B) P _ _ f)) ∧ Smooth (Spec.map (@CommRingCat.ofHom (doubleExtRees E G) P _ _ g)) ∧
      f (u A B) = g (u E G) ∧ f (v A B) = g (v E G) ∧
      ∀ {F : Type} [CommRing F] (x : doubleExtRees A B →+* F) (y : doubleExtRees E G →+* F)
        (w : doubleExtRees M N →+* F), w.comp φ = x.comp a → w.comp ψ = y.comp b →
        ∃ z : P →+* F, z.comp f = x ∧ z.comp g = y := by
  intro P
  obtain ⟨a, e, ca, ea, xa⟩ := regularSpecialization_reesPolynomialEquiv I J A B hA hB
  obtain ⟨b, l, cb, eb, xb⟩ := regularSpecialization_reesPolynomialEquiv K L E G hE hG
  obtain ⟨f, hf, fc, fx⟩ := regularSpecialization_reesPolynomialChange e φ sm (Equiv.sumComm τ σ)
  obtain ⟨g, hg, gc, gx⟩ := regularSpecialization_reesPolynomialChange l ψ sn (Equiv.refl (σ ⊕ τ))
  have mapU {R σ : Type} [CommRing R] {I J : Ideal R} {A B : Ideal (MvPolynomial σ R)}
      (a : doubleExtRees I J →+* doubleExtRees A B)
      (ca : ∀ z d, (a z).val.coeff d = C (z.val.coeff d)) :
      a (u I J) = u A B ∧ a (v I J) = v A B := by
    constructor
    · apply Subtype.ext
      ext d : 2
      rw [ca, u_val, u_val]
      by_cases h : (-1,0) = d <;> simp [AddMonoidAlgebra.coeff_single, h]
    · apply Subtype.ext
      ext d : 2
      rw [ca, v_val, v_val]
      by_cases h : (0,-1) = d <;> simp [AddMonoidAlgebra.coeff_single, h]
  refine ⟨a, b, f, g, ca, cb, hf, hg, ?_, ?_, ?_⟩
  · rw [← (mapU a ca).1, ← (mapU b cb).1, ← ea, ← eb, fc, gc, hu]
  · rw [← (mapU a ca).2, ← (mapU b cb).2, ← ea, ← eb, fc, gc, hv]
  intro F _ x y w hx hy
  let t : σ ⊕ τ → F := Sum.elim (fun i => x (e (X i))) (fun i => y (l (X i)))
  let z := eval₂Hom w t
  refine ⟨z, ?_, ?_⟩
  · have h : (z.comp f).comp e.toRingHom = x.comp e.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change z (f (e (C r))) = x (e (C r))
        rw [fc, ea, show z (C (φ r)) = w (φ r) from eval₂Hom_C _ _ _]
        exact DFunLike.congr_fun hx r
      · intro i
        change z (f (e (X i))) = x (e (X i))
        rw [fx]
        exact eval₂Hom_X' w t (.inl i)
    exact RingHom.ext fun a => by obtain ⟨r, rfl⟩ := e.surjective a; exact DFunLike.congr_fun h r
  · have h : (z.comp g).comp l.toRingHom = y.comp l.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change z (g (l (C r))) = y (l (C r))
        rw [gc, eb, show z (C (ψ r)) = w (ψ r) from eval₂Hom_C _ _ _]
        exact DFunLike.congr_fun hy r
      · intro i
        change z (g (l (X i))) = y (l (X i))
        rw [gx]
        exact eval₂Hom_X' w t (.inr i)
    exact RingHom.ext fun a => by obtain ⟨r, rfl⟩ := l.surjective a; exact DFunLike.congr_fun h r

end HodgeAtoms.Stack

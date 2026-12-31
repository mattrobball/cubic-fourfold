module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_stabilized_pair
import Mathlib.Basic.Finite.Sum

public section
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Lift a point on the left after prescribing the new right-hand normal symbols.
The old right-hand values are determined by the common unstabilized point. -/
theorem regularSpecialization_smoothStabilizedLift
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
      ∀ {F : Type} [CommRing F] (x : doubleExtRees A B →+* F)
        (w : doubleExtRees M N →+* F) (t : τ → F), w.comp φ = x.comp a →
        ∃ z : P →+* F, z.comp f = x ∧ (z.comp g).comp b = w.comp ψ ∧
          ∀ i, ∀ r : doubleExtRees E G, r.val = AddMonoidAlgebra.single (0,1) (X i) →
            z (g r) = t i := by
  intro P
  obtain ⟨a, b, f, g, ca, cb, hf, hg, eu, ev, lift⟩ :=
    regularSpecialization_smoothStabilizedPair I J K L M N φ ψ sm sn hu hv A B E G hA hB hE hG
  refine ⟨a, b, f, g, ca, cb, hf, hg, eu, ev, ?_⟩
  intro F _ x w t hx
  obtain ⟨b', e, cb', eb, xb⟩ := regularSpecialization_reesPolynomialEquiv K L E G hE hG
  have eq : b = b' := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    ext d : 2
    rw [cb, cb']
  subst b'
  let y := (eval₂Hom (w.comp ψ) t).comp e.symm.toRingHom
  have hy : w.comp ψ = y.comp b := by
    apply RingHom.ext
    intro r
    change (w.comp ψ) r = eval₂Hom (w.comp ψ) t (e.symm (b r))
    rw [← eb, e.symm_apply_apply, eval₂Hom_C]
  obtain ⟨z, hz, hz'⟩ := lift x y w hx hy
  refine ⟨z, hz, (congrArg (fun q : doubleExtRees E G →+* F => q.comp b) hz').trans hy.symm, ?_⟩
  intro i r hr
  have er : r = e (X i) := Subtype.ext (hr.trans (xb i).symm)
  refine (DFunLike.congr_fun hz' r).trans ?_
  change eval₂Hom (w.comp ψ) t (e.symm r) = t i
  rw [er, e.symm_apply_apply, eval₂Hom_X']

end HodgeAtoms.Stack

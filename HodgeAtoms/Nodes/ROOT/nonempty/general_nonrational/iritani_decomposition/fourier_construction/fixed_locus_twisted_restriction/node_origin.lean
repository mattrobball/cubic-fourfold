module
public import TauCeti.RingTheory.Node.Jacobian.Locus
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.Deformation.Artin.FormalObject.TruncationPullback

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- The subscheme cut out by the two node coordinates is the pullback
of the origin, with its map to the parameter divisor given by the base map. -/
theorem bigJFixed_node_origin {P B : Type} [CommRing P] [CommRing B]
    (t : P) (f : NodeAlgebra P t →+* B) (J : Ideal B)
    (h : J = Ideal.span {f (coord t 0), f (coord t 1)}) :
    ∃ l : (P ⧸ Ideal.span {t}) →+* (B ⧸ J),
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (Spec.map (CommRingCat.ofHom l)) (Spec.map (CommRingCat.ofHom f))
        (Spec.map (CommRingCat.ofHom (evalZero t).toRingHom)) ∧
      ∀ a : P, l (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk J (f (algebraMap P _ a)) := by
  let := f.toAlgebra
  have hJ : J = (jacobianIdeal t).map f := by
    rw [jacobianIdeal_def,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h]
  let e := (jacobianQuotientEquiv t).toRingEquiv.toCommRingCatIso
  let m := Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.ge)
  refine ⟨m.comp (jacobianQuotientEquiv t).symm.toRingHom,?_,?_⟩
  · apply isPullback_SpecMap_of_isPushout
    refine (Stacks.CommRingCat.isPushout_quotientMap (jacobianIdeal t) J hJ).of_iso
      (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) ?_ (by simp) ?_
    · apply CommRingCat.hom_ext
      apply NodeAlgebra.ringHom_ext
      · intro r
        change jacobianQuotientEquiv t (Ideal.Quotient.mk _ (algebraMap P _ r)) = evalZero t (algebraMap P _ r)
        rw [← jacobianQuotientEquiv_symm_mk,AlgEquiv.apply_symm_apply,AlgHom.commutes]
        rfl
      · change jacobianQuotientEquiv t (Ideal.Quotient.mk _ (coord t 0)) = evalZero t (coord t 0)
        simp
      · change jacobianQuotientEquiv t (Ideal.Quotient.mk _ (coord t 1)) = evalZero t (coord t 1)
        simp
    · ext a
      change m a = m ((jacobianQuotientEquiv t).symm ((jacobianQuotientEquiv t) a))
      rw [AlgEquiv.symm_apply_apply]
  · intro a
    change m ((jacobianQuotientEquiv t).symm _) = _
    rw [jacobianQuotientEquiv_symm_mk]
    rfl
end HodgeAtoms

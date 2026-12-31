module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_polynomial_equiv
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilization_alg_equiv
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.lower_stabilization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_stabilization

public section
open MvPolynomial
open scoped TensorProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Stabilize both graded rings in the same basis. The lower presentation
is an algebra map over the polynomial ambient and its base change agrees
with the upper presentation on every element. -/
theorem regularSpecialization_upperRings {R R' S : Type} [CommRing R] [CommRing R'] [CommRing S]
    (J : Ideal R) (J' : Ideal R') (f : R →+* R') (hj : J ≤ J'.comap f) (ej : J' = J.map f)
    {B : Type} [AddCommGroup B] [Module (R ⧸ J) B] {n : ℕ}
    (e : Module.Basis (Fin n) (R ⧸ J) B) [Algebra (R ⧸ J) S]
    [Algebra (R ⧸ J) J'.AssociatedGraded]
    (r : J.AssociatedGraded →ₐ[R ⧸ J] J'.AssociatedGraded)
    (hr : r.toRingHom = Ideal.AssociatedGraded.map f hj)
    (F : S →ₐ[R ⧸ J] (SymmetricAlgebra (R ⧸ J) B ⊗[R ⧸ J] J.AssociatedGraded))
    (hF : Function.Surjective F) :
    let Q := R ⧸ J
    let K := J.map C ⊔ idealOfVars (Fin n) R
    let K' := J'.map C ⊔ idealOfVars (Fin n) R'
    let T := SymmetricAlgebra Q B ⊗[Q] J.AssociatedGraded
    let T' := SymmetricAlgebra Q B ⊗[Q] J'.AssociatedGraded
    let G := (Algebra.TensorProduct.map (AlgHom.id Q (SymmetricAlgebra Q B)) r).comp F
    letI : Algebra (MvPolynomial (Fin n) R) S :=
      ((algebraMap Q S).comp ((Ideal.Quotient.mk J).comp constantCoeff)).toAlgebra
    let _ : Algebra R T :=
      ((algebraMap Q T).comp (Ideal.Quotient.mk J)).toAlgebra' (fun a x => Algebra.commutes (Ideal.Quotient.mk J a) x)
    let aK : Algebra R K.AssociatedGraded :=
      ((algebraMap (MvPolynomial (Fin n) R) K.AssociatedGraded).comp C).toAlgebra' (fun _ x => mul_comm _ x)
    let _ : SMul R K.AssociatedGraded := aK.toSMul
    ∃ (hk : K ≤ K'.comap (MvPolynomial.map f)) (E : T ≃ₐ[R] K.AssociatedGraded)
      (E' : T' ≃+* K'.AssociatedGraded) (F' : S →ₐ[MvPolynomial (Fin n) R] K.AssociatedGraded),
      (∀ z : J.AssociatedGraded, E ((1 : SymmetricAlgebra Q B) ⊗ₜ[Q] z) =
        Ideal.AssociatedGraded.map C (show J ≤ K.comap C from
          Ideal.map_le_iff_le_comap.mp le_sup_left) z) ∧
      K' = K.map (MvPolynomial.map f) ∧ Function.Surjective F' ∧
      F'.toRingHom = E.toRingEquiv.toRingHom.comp F.toRingHom ∧
      E'.toRingHom.comp G.toRingHom =
        (Ideal.AssociatedGraded.map (MvPolynomial.map f) hk).comp F'.toRingHom := by
  intro Q K K' T T' G
  let := ((algebraMap Q S).comp ((Ideal.Quotient.mk J).comp
    (constantCoeff : MvPolynomial (Fin n) R →+* R))).toAlgebra
  intro a b c
  let : CommRing T := Algebra.TensorProduct.instCommRing (R := Q) (A := SymmetricAlgebra Q B) (B := J.AssociatedGraded)
  let : CommRing T' := Algebra.TensorProduct.instCommRing (R := Q) (A := SymmetricAlgebra Q B) (B := J'.AssociatedGraded)
  have hJK : J ≤ K.comap C := Ideal.map_le_iff_le_comap.mp le_sup_left
  have hJK' : J' ≤ K'.comap C := Ideal.map_le_iff_le_comap.mp le_sup_left
  have hX (i : Fin n) : X i ∈ K ^ 1 := by
    rw [pow_one]
    exact (le_sup_right : idealOfVars (Fin n) R ≤ K) (Ideal.subset_span (Set.mem_range_self i))
  have hX' (i : Fin n) : X i ∈ K' ^ 1 := by
    rw [pow_one]
    exact (le_sup_right : idealOfVars (Fin n) R' ≤ K') (Ideal.subset_span (Set.mem_range_self i))
  have ek : K' = K.map (MvPolynomial.map f) := by
    have hc : (MvPolynomial.map f).comp C = (C : R' →+* MvPolynomial (Fin n) R').comp f :=
      RingHom.ext fun a => MvPolynomial.map_C f a
    dsimp only [K, K', idealOfVars]
    rw [ej, Ideal.map_sup, Ideal.map_map, Ideal.map_map, hc, Ideal.map_span, ← Set.range_comp]
    simp only [Function.comp_def, MvPolynomial.map_X]
  have hk := Ideal.map_le_iff_le_comap.mp ek.ge
  obtain ⟨E, ex, ez⟩ := regularSpecialization_stabilizationAlgEquiv J e K rfl hJK hX
  obtain ⟨E', ex', ez'⟩ := regularSpecialization_upperPolynomialEquiv J' e K' rfl hJK' hX'
  obtain ⟨F', hF', ef⟩ := regularSpecialization_lowerStabilization J K hX (S := S) (T := T) F hF E.toRingEquiv (fun r => E.commutes r)
  refine ⟨hk, E, E', F', ez, ek, hF', ef, ?_⟩
  rw [ef]
  let g := Algebra.TensorProduct.map (AlgHom.id Q (SymmetricAlgebra Q B)) r
  refine regularSpecialization_upperStabilization J J' K K' rfl hJK hJK' hX hX' f hj hk (T := T) (T' := T')
    E.toRingEquiv E' (fun i => SymmetricAlgebra.ι Q B (e i) ⊗ₜ[Q] (1 : J.AssociatedGraded))
    (fun i => SymmetricAlgebra.ι Q B (e i) ⊗ₜ[Q] (1 : J'.AssociatedGraded))
    (fun a => (1 : SymmetricAlgebra Q B) ⊗ₜ[Q] a) (fun a => (1 : SymmetricAlgebra Q B) ⊗ₜ[Q] a)
    ex ez ex' ez' g.toRingHom ?_ ?_ F.toRingHom (RingHom.id S) G.toRingHom rfl
  · intro i
    change SymmetricAlgebra.ι Q B (e i) ⊗ₜ[Q] r 1 = _
    rw [map_one]
  · intro a
    exact congrArg (fun t => (1 : SymmetricAlgebra Q B) ⊗ₜ[Q] t) (DFunLike.congr_fun hr a)
end HodgeAtoms.Stack

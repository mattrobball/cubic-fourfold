module
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot

public section
open scoped TensorProduct
open MvPolynomial Ideal.AssociatedGraded
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The old base, the original first and second symbols and the new second
symbols determine a point of the stabilized tensor of normal cones. -/
theorem regularSpecialization_gradedSymbols {R F τ : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (E G : Ideal (MvPolynomial τ R))
    (hE : I.map C = E) (hG : J.map C ⊔ Ideal.span (Set.range X) = G)
    (x y : (E.AssociatedGraded ⊗[MvPolynomial τ R] G.AssociatedGraded) →+* F)
    (base : ∀ r : R, x (algebraMap (MvPolynomial τ R) E.AssociatedGraded (C r) ⊗ₜ[MvPolynomial τ R] (1 : G.AssociatedGraded)) =
      y (algebraMap (MvPolynomial τ R) E.AssociatedGraded (C r) ⊗ₜ[MvPolynomial τ R] (1 : G.AssociatedGraded)))
    (left : ∀ r ∈ I, ∀ h : C r ∈ E ^ 1,
      x (mk E 1 ⟨C r,h⟩ ⊗ₜ[MvPolynomial τ R] (1 : G.AssociatedGraded)) =
      y (mk E 1 ⟨C r,h⟩ ⊗ₜ[MvPolynomial τ R] (1 : G.AssociatedGraded)))
    (right : ∀ r ∈ J, ∀ h : C r ∈ G ^ 1,
      x ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ R] mk G 1 ⟨C r,h⟩) =
      y ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ R] mk G 1 ⟨C r,h⟩))
    (vars : ∀ i, ∀ h : X i ∈ G ^ 1,
      x ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ R] mk G 1 ⟨X i,h⟩) =
      y ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ R] mk G 1 ⟨X i,h⟩)) :
    x = y := by
  let A := MvPolynomial τ R
  let T := E.AssociatedGraded ⊗[A] G.AssociatedGraded
  have hx (i : τ) : X i ∈ G := by
    rw [← hG]
    exact Ideal.mem_sup_right
      (show X i ∈ Ideal.span (Set.range (X : τ → A)) from Ideal.subset_span ⟨i,rfl⟩)
  let m : A →+* T := (Algebra.TensorProduct.includeRight (R := A) (A := E.AssociatedGraded) (B := G.AssociatedGraded)).toRingHom.comp (algebraMap A G.AssociatedGraded)
  have hb : x.comp m = y.comp m := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change x ((1 : E.AssociatedGraded) ⊗ₜ[A] (algebraMap A G.AssociatedGraded (C r))) = y ((1 : E.AssociatedGraded) ⊗ₜ[A] (algebraMap A G.AssociatedGraded (C r)))
      rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
      exact base r
    · intro i
      have h : algebraMap A G.AssociatedGraded (X i) = 0 := by
        rw [← algebraMap_quotient_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hx i), map_zero]
      change x ((1 : E.AssociatedGraded) ⊗ₜ[A] (algebraMap A G.AssociatedGraded (X i))) = y ((1 : E.AssociatedGraded) ⊗ₜ[A] (algebraMap A G.AssociatedGraded (X i)))
      rw [h,
        TensorProduct.tmul_zero, map_zero, map_zero]
  have ext {σ : Type} (K : Ideal A) (a : σ → A) (ha : ∀ i, a i ∈ K)
      (hs : K ≤ Ideal.span (Set.range a)) (u v : K.AssociatedGraded →+* F)
      (h₀ : ∀ r, u (algebraMap A _ r) = v (algebraMap A _ r))
      (h₁ : ∀ i, ∀ h : a i ∈ K ^ 1, u (mk K 1 ⟨a i,h⟩) = v (mk K 1 ⟨a i,h⟩)) : u = v := by
    let p := mvPolynomialHom (I := K) (a := a) ha
    apply RingHom.ext
    intro z
    obtain ⟨q, rfl⟩ := mvPolynomialHom_surjective (I := K) (a := a) ha hs z
    have eq : u.comp p.toRingHom = v.comp p.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, p,
          mvPolynomialHom_def, aeval_C, algebraMap_quotient_mk, h₀]
      · intro i
        change u (p (X i)) = v (p (X i))
        unfold p
        rw [mvPolynomialHom_X]
        exact h₁ i _
    exact DFunLike.congr_fun eq q
  apply Algebra.TensorProduct.ringHom_ext
  · apply ext E (fun i : I => C (i : R))
    · intro i
      exact hE ▸ Ideal.mem_map_of_mem C i.property
    · rw [← hE]
      exact Ideal.map_le_iff_le_comap.mpr fun r hr => Ideal.subset_span ⟨⟨r,hr⟩,rfl⟩
    · intro r
      change x ((algebraMap A E.AssociatedGraded r) ⊗ₜ[A] (1 : G.AssociatedGraded)) =
        y ((algebraMap A E.AssociatedGraded r) ⊗ₜ[A] (1 : G.AssociatedGraded))
      rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact DFunLike.congr_fun hb r
    · exact fun i h => left i i.property h
  · apply ext G (Sum.elim (fun i : J => C (i : R)) X)
    · rintro (i | i)
      · rw [← hG]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem C i.property)
      · exact hx i
    · rw [← hG]
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun r hr =>
        Ideal.subset_span ⟨Sum.inl ⟨r,hr⟩,rfl⟩) (Ideal.span_le.mpr ?_)
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span ⟨Sum.inr i,rfl⟩
    · intro r
      exact DFunLike.congr_fun hb r
    · rintro (i | i) h
      · exact right i i.property h
      · exact vars i h

end HodgeAtoms.Stack

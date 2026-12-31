module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_symbols
public section
open scoped TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees Ideal.AssociatedGraded
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_symbolRestriction {R S H F : Type}
    [CommRing R] [CommRing S] [CommRing H] [CommRing F]
    (I J : Ideal R) (A B : Ideal S) (M L : Ideal H)
    (f : R →+* H) (g : R →+* S)
    (hf : I ≤ M.comap f) (hg : I ≤ A.comap g) (kf : J ≤ L.comap f) (kg : J ≤ B.comap g)
    (φ : doubleExtRees I J →+* doubleExtRees M L)
    (α : doubleExtRees I J →+* doubleExtRees A B)
    (cf : ∀ z d, (φ z).val.coeff d = f (z.val.coeff d))
    (cg : ∀ z d, (α z).val.coeff d = g (z.val.coeff d))
    (p : (doubleExtRees A B ⧸ Ideal.span {u A B,v A B}) →+* F)
    (x : doubleExtRees M L →+* F)
    (eq : x.comp φ = (p.comp (Ideal.Quotient.mk _)).comp α) :
    let t := p.comp (tensorToQuot A B).toRingHom
    ∃ (a : M.AssociatedGraded →+* F) (b : L.AssociatedGraded →+* F),
      a.comp (algebraMap H _) = x.comp (algebraMap H _) ∧
      b.comp (algebraMap H _) = x.comp (algebraMap H _) ∧
      a.comp (map f hf) = (t.comp Algebra.TensorProduct.includeLeftRingHom).comp (map g hg) ∧
      b.comp (map f kf) = (t.comp Algebra.TensorProduct.includeRight.toRingHom).comp (map g kg) ∧
      (∀ (r : H) (hr : r ∈ M ^ 1) (z : doubleExtRees M L),
        z.val = AddMonoidAlgebra.single (1,0) r → a (mk M 1 ⟨r,hr⟩) = x z) ∧
      ∀ (r : H) (hr : r ∈ L ^ 1) (z : doubleExtRees M L),
        z.val = AddMonoidAlgebra.single (0,1) r → b (mk L 1 ⟨r,hr⟩) = x z := by
  intro t
  have co {T : Type} [CommRing T] {K N : Ideal T}
      {ψ : doubleExtRees I J →+* doubleExtRees K N} (h : R →+* T)
      (ch : ∀ z d, (ψ z).val.coeff d = h (z.val.coeff d))
      (z : doubleExtRees I J) (d : ℤ × ℤ) (r : R) (hz : z.val = AddMonoidAlgebra.single d r) :
      (ψ z).val = AddMonoidAlgebra.single d (h r) := by
    ext e : 2
    rw [ch,hz]
    by_cases h : d = e <;> simp [AddMonoidAlgebra.coeff_single,h]
  have key (z : doubleExtRees I J) : x (φ z) = p (Ideal.Quotient.mk _ (α z)) :=
    DFunLike.congr_fun eq z
  have hu : x (u M L) = 0 := by
    have e := key (u I J)
    rw [show φ (u I J) = u M L from Subtype.ext (by rw [co f cf _ _ _ (u_val I J),map_one,u_val]),
        show α (u I J) = u A B from Subtype.ext (by rw [co g cg _ _ _ (u_val I J),map_one,u_val]),
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero] at e
    exact e
  have hv : x (v M L) = 0 := by
    have e := key (v I J)
    rw [show φ (v I J) = v M L from Subtype.ext (by rw [co f cf _ _ _ (v_val I J),map_one,v_val]),
        show α (v I J) = v A B from Subtype.ext (by rw [co g cg _ _ _ (v_val I J),map_one,v_val]),
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero] at e
    exact e
  obtain ⟨a,b,ha,hb,ea,eb⟩ := regularSpecialization_reesSymbols M L x hu hv
  have base (r : R) : x (algebraMap H _ (f r)) = t (algebraMap S A.AssociatedGraded (g r) ⊗ₜ[S] (1 : B.AssociatedGraded)) := by
    have e := key (algebraMap R _ r)
    rw [show φ (algebraMap R _ r) = algebraMap H _ (f r) from Subtype.ext (co f cf _ 0 r rfl),
        show α (algebraMap R _ r) = algebraMap S (doubleExtRees A B) (g r) from Subtype.ext (co g cg _ 0 r rfl)] at e
    change _ = p (tensorToQuot A B (algebraMap S A.AssociatedGraded (g r) ⊗ₜ[S] (1 : B.AssociatedGraded)))
    rw [← Algebra.TensorProduct.algebraMap_apply,AlgHom.commutes,← Ideal.Quotient.mk_algebraMap]
    exact e
  have ext {σ : Type} (K : Ideal R) (a : σ → R) (ha : ∀ i, a i ∈ K)
      (hs : K ≤ Ideal.span (Set.range a)) (u v : K.AssociatedGraded →+* F)
      (h₀ : ∀ r, u (algebraMap R _ r) = v (algebraMap R _ r))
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
          mvPolynomialHom_def, MvPolynomial.aeval_C, algebraMap_quotient_mk, h₀]
      · intro i
        change u (p (MvPolynomial.X i)) = v (p (MvPolynomial.X i))
        unfold p
        rw [mvPolynomialHom_X]
        exact h₁ i _
    exact DFunLike.congr_fun eq q
  refine ⟨a,b,ha,hb,?_,?_,ea,eb⟩
  · apply ext I (fun i : I => (i : R)) (fun i => i.property)
      (fun r hr => Ideal.subset_span ⟨⟨r,hr⟩,rfl⟩)
    · intro r
      simp only [RingHom.comp_apply,map_algebraMap]
      exact (DFunLike.congr_fun ha (f r)).trans (base r)
    · intro i hi
      let z := mono I J (1,0) i (by simp)
      have hz := mono_val I J (1,0) i (by simp)
      simp only [RingHom.comp_apply,map_mk]
      exact (ea _ _ (φ z) (co f cf z _ _ hz)).trans ((key z).trans
        (congrArg p ((regularSpecialization_tensorSymbols A B).1 (g i) (hg i.property)
          (α z) (co g cg z _ _ hz))).symm)
  · apply ext J (fun i : J => (i : R)) (fun i => i.property)
      (fun r hr => Ideal.subset_span ⟨⟨r,hr⟩,rfl⟩)
    · intro r
      simp only [RingHom.comp_apply,map_algebraMap]
      change b _ = t ((1 : A.AssociatedGraded) ⊗ₜ[S] algebraMap S B.AssociatedGraded (g r))
      rw [← Algebra.TensorProduct.algebraMap_apply']
      rw [Algebra.TensorProduct.algebraMap_apply]
      exact (DFunLike.congr_fun hb (f r)).trans (base r)
    · intro i hi
      let z := mono I J (0,1) i (by simp)
      have hz := mono_val I J (0,1) i (by simp)
      simp only [RingHom.comp_apply,map_mk]
      exact (eb _ _ (φ z) (co f cf z _ _ hz)).trans ((key z).trans
        (congrArg p ((regularSpecialization_tensorSymbols A B).2 (g i) (kg i.property)
          (α z) (co g cg z _ _ hz))).symm)
end HodgeAtoms.Stack

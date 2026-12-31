module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_restriction
public section
open scoped TensorProduct Classical
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees Ideal.AssociatedGraded
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_firstEquation {R S H F : Type}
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
    ∀ {R' S' : Type} [CommRing R'] [CommRing S']
      (J' D' : Ideal R') (E G : Ideal S') (f' : R' →+* H) (g' : R' →+* S')
      (ψ : doubleExtRees J' D' →+* doubleExtRees M L)
      (_ : ∀ z d, (ψ z).val.coeff d = f' (z.val.coeff d))
      (y₂ : (E.AssociatedGraded ⊗[S'] G.AssociatedGraded) →+* F),
      (∀ r : R', y₂ (algebraMap S' E.AssociatedGraded (g' r) ⊗ₜ[S'] (1 : G.AssociatedGraded)) =
        x (algebraMap H _ (f' r))) →
    let a₁ := t.comp Algebra.TensorProduct.includeLeftRingHom
    let a₂ := y₂.comp Algebra.TensorProduct.includeLeftRingHom
    ∀ {A₀ B₀ : Type} [CommRing A₀] [CommRing B₀]
      (K₁ : Ideal A₀) (K₂ : Ideal B₀) (r : A₀ →+* R) (s : B₀ →+* R')
      (_ : K₁.map r = I) (_ : K₂.map s = J') (_ : J'.map g' ≤ E) (_ : J'.map f' ≤ M)
      (hrf : K₁ ≤ M.comap (f.comp r)) (hrg : K₁ ≤ A.comap (g.comp r))
      (hsf : K₂ ≤ M.comap (f'.comp s)) (hsg : K₂ ≤ E.comap (g'.comp s)),
    (∀ a : M.AssociatedGraded →+* F,
      a.comp (algebraMap H _) = x.comp (algebraMap H _) →
      a.comp (map (f.comp r) hrf) = a₁.comp (map (g.comp r) hrg) →
      a.comp (map (f'.comp s) hsf) = a₂.comp (map (g'.comp s) hsg)) →
    ∀ z ∈ J', ∀ w : doubleExtRees J' D', w.val = AddMonoidAlgebra.single (1,0) z →
      x (ψ w) = if hz : g' z ∈ E ^ 1 then
        y₂ (mk E 1 ⟨g' z,hz⟩ ⊗ₜ[S'] (1 : G.AssociatedGraded)) else 0 := by
  intro t R' S' _ _ J' D' E G f' g' ψ cψ y₂ hbase a₁ a₂ A₀ B₀ _ _ K₁ K₂ r s hr hs
    hg' hf' hrf hrg hsf hsg transfer z hz w hw
  obtain ⟨a,_,ha,_,ea,_,ev,_⟩ :=
    regularSpecialization_symbolRestriction I J A B M L f g hf hg kf kg φ α cf cg p x eq
  have hr₀ := Ideal.map_le_iff_le_comap.mp hr.le
  have es := transfer a ha (by
    rw [← Ideal.AssociatedGraded.map_comp f r hf hr₀ hrf,
      ← Ideal.AssociatedGraded.map_comp g r hg hr₀ hrg,
      ← RingHom.comp_assoc, ← RingHom.comp_assoc, ea])
  have hf₀ := Ideal.map_le_iff_le_comap.mp hf'
  have hg₀ := Ideal.map_le_iff_le_comap.mp hg'
  have ext {σ : Type} (K : Ideal R') (a : σ → R') (ha : ∀ i, a i ∈ K)
      (hs : K ≤ Ideal.span (Set.range a)) (u v : K.AssociatedGraded →+* F)
      (h₀ : ∀ r, u (algebraMap R' _ r) = v (algebraMap R' _ r))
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
  have e : a.comp (map f' hf₀) = a₂.comp (map g' hg₀) := by
    apply ext J' (fun i : K₂ => s i)
    · intro i
      exact hs ▸ Ideal.mem_map_of_mem s i.property
    · rw [← hs]
      exact Ideal.map_le_iff_le_comap.mpr fun z hz => Ideal.subset_span ⟨⟨z,hz⟩,rfl⟩
    · intro r
      simp only [RingHom.comp_apply, map_algebraMap]
      exact (DFunLike.congr_fun ha (f' r)).trans (hbase r).symm
    · intro i hi
      have h := DFunLike.congr_fun es (mk K₂ 1 ⟨i,by simp⟩)
      simp only [RingHom.comp_apply, map_mk] at h ⊢
      exact h
  have hz' : z ∈ J' ^ 1 := by simpa using hz
  have he := DFunLike.congr_fun e (mk J' 1 ⟨z,hz'⟩)
  simp only [RingHom.comp_apply, map_mk] at he
  rw [dite_eq_left (show g' z ∈ E ^ 1 by simpa using (show g' z ∈ E from hg₀ hz))]
  refine Eq.trans (ev (f' z) (by simpa using (show f' z ∈ M from hf₀ hz)) (ψ w) ?_).symm he
  ext d : 2
  rw [cψ,hw]
  by_cases h : (1,0) = d <;> simp [AddMonoidAlgebra.coeff_single,h]
end HodgeAtoms.Stack

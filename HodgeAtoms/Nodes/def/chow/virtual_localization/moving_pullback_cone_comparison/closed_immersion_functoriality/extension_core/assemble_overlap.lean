module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.etale_jet
public import Mathlib.Algebra.MvPolynomial.Basic
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.jet_rows

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The two polynomial charts have an integral smooth overlap at the specified pair of
points, given a common affine refinement and compatible frames on the first neighbourhood. -/
theorem coneSpecialization_assembleOverlap {k A L : Type} [Field k] [CommRing A] [Field L]
    {P R : CommRingCat.{0}} [Algebra k R] [Algebra k A] [Algebra.Smooth k R] [IsNoetherianRing A]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k R)))]
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (I₀ J₀ : Ideal P) (U V : Ideal R)
    {σ δ τ ε : Type} [Fintype σ] [Fintype δ]
    (α : σ → P) (β : δ → P) (γ : τ → R) (η : ε → R)
    (a : Spec (.of L) ⟶ Spec (.of (MvPolynomial (σ ⊕ δ) (P ⧸ J₀))))
    (b : Spec (.of L) ⟶ Spec (.of (MvPolynomial (τ ⊕ ε) (R ⧸ V))))
    (p : P →+* A) [Etale (Spec.map (CommRingCat.ofHom p))]
    (I J : Ideal A) (le : I ≤ J) (ei : I₀.map p = I) (ej : J₀.map p = J)
    (u : R →ₐ[k] (A ⧸ I ^ 2)) (c : R ⧸ U →+* A ⧸ I)
    [Etale (Spec.map (CommRingCat.ofHom c))]
    (hc : ∀ x, Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (u x) =
      c (Ideal.Quotient.mk U x))
    (hi : U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)))
    (hj : V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)))
    {K : Type} [Field K] (r : Spec (.of K) ⟶ Spec (.of L)) (y : A →+* K) (hy : I ≤ RingHom.ker y) :
    let X := (Spec.preimage (r ≫ a)).hom
    let Y := (Spec.preimage (r ≫ b)).hom
    (∀ z : P, X (MvPolynomial.C (Ideal.Quotient.mk J₀ z)) = y (p z)) →
    (∀ z : R, Y (MvPolynomial.C (Ideal.Quotient.mk V z)) =
      Ideal.Quotient.lift I y hy (c (Ideal.Quotient.mk U z))) →
    let frame := fun {ι κ : Type} (M : Ideal A) (h : I ^ 2 ≤ M)
        (a₁ : ι → P) (b₁ : κ → R) (s : ι → K) (t : κ → K) =>
      ∃ (D : Type 1) (_ : AddCommGroup D) (_ : Module A D)
        (l : D →ₛₗ[Ideal.Quotient.mk M] (A ⧸ M)) (v : D →ₛₗ[y] K)
        (e : ι → D) (e' : κ → D),
        Submodule.span A (Set.range e) = ⊤ ∧
        (∀ i, l (e i) = Ideal.Quotient.mk M (p (a₁ i))) ∧ (∀ i, v (e i) = s i) ∧
        (∀ j, l (e' j) = Ideal.Quotient.factor h (u (b₁ j))) ∧ (∀ j, v (e' j) = t j)
    frame (J * I) (by rw [pow_two]; exact Ideal.mul_mono le le_rfl) α γ
      (fun i => X (MvPolynomial.X (.inl i))) (fun j => Y (MvPolynomial.X (.inl j))) →
    frame (I ⊔ J ^ 2) ((Ideal.pow_le_self (by decide : 2 ≠ 0)).trans le_sup_left) β η
      (fun i => X (MvPolynomial.X (.inr i))) (fun j => Y (MvPolynomial.X (.inr j))) →
    ∃ (S : CommRingCat.{0}) (_ : IsDomain S) (I' J' : Ideal S) (f : P ⟶ S) (g : R ⟶ S),
      Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧
      I₀.map f.hom = I' ∧ J₀.map f.hom = J' ∧ U.map g.hom = I' ∧ V.map g.hom = J' ∧
      ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (y : S →+* L'),
        let X := (Spec.preimage (r ≫ a)).hom
        let Y := (Spec.preimage (r ≫ b)).hom
        (∀ z : P, X (MvPolynomial.C (Ideal.Quotient.mk J₀ z)) = y (f z)) ∧
        (∀ z : R, Y (MvPolynomial.C (Ideal.Quotient.mk V z)) = y (g z)) ∧
        (∀ j, ∃ h : σ → S, g (γ j) - ∑ i, h i * f (α i) ∈ J' * I' ∧
          Y (MvPolynomial.X (.inl j)) = ∑ i, y (h i) * X (MvPolynomial.X (.inl i))) ∧
        (∀ j, ∃ h : δ → S, g (η j) - ∑ i, h i * f (β i) ∈ I' ⊔ J' ^ 2 ∧
          Y (MvPolynomial.X (.inr j)) = ∑ i, y (h i) * X (MvPolynomial.X (.inr i))) := by
  intro X Y hx hy' frame f₁ f₂
  obtain ⟨S, dom, f, g, z, ef, eg, ez, e₁, e₂, lift⟩ :=
    coneSpecialization_etaleJet d I J le U V u c hc hi hj y hy
  have rows {ι κ : Type} [Fintype ι] (M : Ideal A) (h : I ^ 2 ≤ M) (a₁ : ι → P)
      (b₁ : κ → R) (s : ι → K) (t : κ → K) (hf : frame M h a₁ b₁ s t) :
      ∀ j, ∃ H : ι → S, g (b₁ j) - ∑ i, H i * f (p (a₁ i)) ∈ M.map f ∧
        t j = ∑ i, z (H i) * s i := by
    obtain ⟨D, ad, md, l, v, e, e', he, ha, hv, hb, ht⟩ := hf
    subst y
    exact coneSpecialization_jetRows _ _ h u.toRingHom f g z lift l v e he (p ∘ a₁) s ha hv b₁ t e' hb ht
  refine ⟨S, dom, I.map f, J.map f, CommRingCat.ofHom (f.comp p), CommRingCat.ofHom g,
    ?_, inferInstance, ?_, ?_, e₁.symm, e₂.symm, K, inferInstance, r, z, ?_, ?_, ?_, ?_⟩
  · change Smooth (Spec.map (CommRingCat.ofHom p ≫ CommRingCat.ofHom f))
    rw [Spec.map_comp]
    infer_instance
  · exact (Ideal.map_map (I := I₀) p f).symm.trans (congrArg (Ideal.map f) ei)
  · exact (Ideal.map_map (I := J₀) p f).symm.trans (congrArg (Ideal.map f) ej)
  · exact fun x => (hx x).trans (DFunLike.congr_fun ez (p x)).symm
  · intro x
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (u x)
    have h : (I ^ 2).map f ≤ RingHom.ker z := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun b hb => (DFunLike.congr_fun ez b).trans (hy (Ideal.pow_le_self (by decide : 2 ≠ 0) hb))
    have e := RingHom.mem_ker.mp (h (lift x t ht.symm))
    rw [map_sub, sub_eq_zero] at e
    have h' := hy' x
    rw [← hc, ← ht] at h'
    exact h'.trans ((DFunLike.congr_fun ez t).symm.trans e.symm)
  · have h := rows _ _ _ _ _ _ f₁
    rw [Ideal.map_mul] at h
    exact h
  · have h := rows _ _ _ _ _ _ f₂
    rw [Ideal.map_sup, Ideal.map_pow] at h
    exact h

end HodgeAtoms.Stack

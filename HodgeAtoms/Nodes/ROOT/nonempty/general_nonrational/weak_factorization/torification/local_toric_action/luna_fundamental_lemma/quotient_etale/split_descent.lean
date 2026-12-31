module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Formal étaleness descends along a ring map `R → A` which has an `R`-linear retraction. -/
theorem formallyEtale_of_split_baseChange {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (r : A →ₗ[R] R) (hr : r 1 = 1)
    [Algebra.FormallyEtale A (A ⊗[R] B)] : Algebra.FormallyEtale R B := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro C _ _ I hI
  let inc : C →ₐ[R] A ⊗[R] C := Algebra.TensorProduct.includeRight
  let s : A ⊗[R] C →ₗ[R] C := (TensorProduct.lid R C).toLinearMap ∘ₗ LinearMap.rTensor C r
  have hs : ∀ (a : A) (c : C), s (a ⊗ₜ c) = r a • c := fun a c => by simp [s]
  have hsinc : ∀ c, s (inc c) = c := fun c => by simp [inc, hs, hr]
  have hinj : Function.Injective inc := Function.LeftInverse.injective hsinc
  let J : Ideal (A ⊗[R] C) := I.map inc
  have hJ : J ^ 2 = ⊥ := by
    simp only [J, ← Ideal.map_pow, hI, Ideal.map_bot]
  have hJmem : ∀ x ∈ J, ∀ y, s (y * x) ∈ I := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro y
      have h : s (y * inc i) = s y * i := by
        induction y using TensorProduct.inductionOn with
        | tmul a c => simp [inc, hs]
        | add y z hy hz => simp only [add_mul, map_add, hy, hz]
      rw [h]
      exact I.mul_mem_left _ hi
    | zero => simp
    | add x y _ _ hx hy =>
      intro z
      rw [mul_add, map_add]
      exact I.add_mem (hx z) (hy z)
    | smul a x _ hx =>
      intro y
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  have hbij := (Algebra.FormallyEtale.iff_comp_bijective (R := A) (A := A ⊗[R] B)).mp inferInstance
  constructor
  · intro g₁ g₂ hg
    have key : Algebra.TensorProduct.map (AlgHom.id A A) g₁ =
        Algebra.TensorProduct.map (AlgHom.id A A) g₂ := by
      apply (hbij J hJ).1
      apply Algebra.TensorProduct.ext
      · exact Algebra.ext_id _ _ _
      · apply AlgHom.ext
        intro b
        have hb : g₁ b - g₂ b ∈ I := Ideal.Quotient.eq.mp (AlgHom.congr_fun hg b)
        have : inc (g₁ b) - inc (g₂ b) ∈ J := by
          rw [← map_sub]
          exact Ideal.mem_map_of_mem _ hb
        exact Ideal.Quotient.eq.mpr this
    apply AlgHom.ext
    intro b
    apply hinj
    exact AlgHom.congr_fun key (1 ⊗ₜ b)
  · intro g
    have hIJ : I ≤ J.comap inc := Ideal.le_comap_map
    let gbar : B →ₐ[R] (A ⊗[R] C) ⧸ J := (Ideal.quotientMapₐ J inc hIJ).comp g
    obtain ⟨f, hf⟩ := (hbij J hJ).2 (Algebra.TensorProduct.lift
      (Algebra.ofId A ((A ⊗[R] C) ⧸ J)) gbar (fun _ _ => Commute.all _ _))
    let h : B →ₐ[R] A ⊗[R] C := (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
    have hlift : ∀ b, ∃ c : C, g b = Ideal.Quotient.mk I c ∧ h b - inc c ∈ J := by
      intro b
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (g b)
      refine ⟨c, hc.symm, Ideal.Quotient.eq.mp ?_⟩
      have h1 := AlgHom.congr_fun hf (1 ⊗ₜ b)
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h1
      change Ideal.Quotient.mk J (h b) = Ideal.Quotient.mk J (inc c)
      refine h1.trans ?_
      change (Ideal.quotientMapₐ J inc hIJ) (g b) = _
      rw [← hc]
      rfl
    let i₁ : A ⊗[R] C →ₐ[A] A ⊗[R] (A ⊗[R] C) := Algebra.TensorProduct.map (AlgHom.id A A) inc
    let i₂ : A ⊗[R] C →ₐ[R] A ⊗[R] (A ⊗[R] C) := Algebra.TensorProduct.includeRight
    let JD : Ideal (A ⊗[R] (A ⊗[R] C)) := J.map i₂
    have hJD : JD ^ 2 = ⊥ := by
      simp only [JD, ← Ideal.map_pow, hJ, Ideal.map_bot]
    have hi₁ : ∀ x ∈ J, i₁ x ∈ JD := by
      intro x hx
      have h1 : J.map (i₁.restrictScalars R) = JD := by
        simp only [J, JD, Ideal.map_mapₐ]
        congr 1
      rw [← h1]
      exact Ideal.mem_map_of_mem (i₁.restrictScalars R) hx
    have key : i₁.comp f = Algebra.TensorProduct.lift (Algebra.ofId A (A ⊗[R] (A ⊗[R] C)))
        (i₂.comp h) (fun _ _ => Commute.all _ _) := by
      apply (hbij JD hJD).1
      apply Algebra.TensorProduct.ext
      · exact Algebra.ext_id _ _ _
      · apply AlgHom.ext
        intro b
        obtain ⟨c, -, hc⟩ := hlift b
        have : i₁ (h b) - i₂ (h b) ∈ JD := by
          have h2 : i₁ (inc c) = i₂ (inc c) := rfl
          have h3 : i₁ (h b) - i₂ (h b) = i₁ (h b - inc c) - i₂ (h b - inc c) := by
            rw [map_sub, map_sub, h2]
            ring
          rw [h3]
          exact JD.sub_mem (hi₁ _ hc) (Ideal.mem_map_of_mem i₂ hc)
        have h4 := Ideal.Quotient.eq.mpr this
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          Ideal.Quotient.mkₐ_eq_mk, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        exact h4
    have hh : ∀ b, inc (s (h b)) = h b := by
      intro b
      have h1 : i₁ (h b) = i₂ (h b) := by
        have h2 := AlgHom.congr_fun key (1 ⊗ₜ b)
        simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.lift_tmul, map_one,
          one_mul] at h2
        exact h2
      let ρ : A ⊗[R] (A ⊗[R] C) →ₗ[R] A ⊗[R] C :=
        (TensorProduct.lid R (A ⊗[R] C)).toLinearMap ∘ₗ LinearMap.rTensor (A ⊗[R] C) r
      have hρ₂ : ∀ x, ρ (i₂ x) = x := fun x => by simp [ρ, i₂, hr]
      have hρ₁ : ∀ x, ρ (i₁ x) = inc (s x) := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a c => simp [ρ, i₁, inc, hs]
        | add y z hy hz => simp only [map_add, hy, hz]
      rw [← hρ₁, h1, hρ₂]
    let g' : B →ₐ[R] C :=
      { toFun := fun b => s (h b)
        map_one' := hinj (by rw [hh, map_one, map_one])
        map_mul' := fun x y => hinj (by rw [hh, map_mul, map_mul, hh, hh])
        map_zero' := by simp
        map_add' := fun x y => by simp
        commutes' := fun a => hinj (by rw [hh, AlgHom.commutes, AlgHom.commutes]) }
    refine ⟨g', ?_⟩
    apply AlgHom.ext
    intro b
    obtain ⟨c, hgc, hc⟩ := hlift b
    rw [hgc]
    refine Ideal.Quotient.eq.mpr ?_
    have h1 := hJmem _ hc 1
    rwa [one_mul, map_sub, hsinc] at h1

/-- Étaleness descends along a morphism of affine schemes `q : X ⟶ Q` whose ring of functions
splits linearly over that of `Q`. -/
theorem etale_of_etale_pullback_fst_of_split {X Q U : Scheme.{u}} [IsAffine X] [IsAffine Q]
    [IsAffine U] (q : X ⟶ Q) (h : U ⟶ Q) [LocallyOfFinitePresentation h]
    (r : Γ(X, ⊤) →+ Γ(Q, ⊤)) (hr1 : r 1 = 1)
    (hr : ∀ (a : Γ(Q, ⊤)) (b : Γ(X, ⊤)), r (q.appTop a * b) = a * r b)
    [Etale (pullback.fst q h)] : Etale h := by
  let : Algebra Γ(Q, ⊤) Γ(X, ⊤) := q.appTop.hom.toAlgebra
  let : Algebra Γ(Q, ⊤) Γ(U, ⊤) := h.appTop.hom.toAlgebra
  let fq : Spec Γ(X, ⊤) ⟶ Spec Γ(Q, ⊤) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(Q, ⊤) Γ(X, ⊤)))
  let fh : Spec Γ(U, ⊤) ⟶ Spec Γ(Q, ⊤) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(Q, ⊤) Γ(U, ⊤)))
  have hq : q ≫ Q.isoSpec.hom = X.isoSpec.hom ≫ fq := (Scheme.isoSpec_hom_naturality q).symm
  have hh : h ≫ Q.isoSpec.hom = U.isoSpec.hom ≫ fh := (Scheme.isoSpec_hom_naturality h).symm
  have hfh : fh = U.isoSpec.inv ≫ h ≫ Q.isoSpec.hom := by
    rw [hh, Iso.inv_hom_id_assoc]
  have hfp : Algebra.FinitePresentation Γ(Q, ⊤) Γ(U, ⊤) := by
    have h1 : LocallyOfFinitePresentation fh := by
      rw [hfh]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp h1
  have het : Etale (pullback.fst fq fh) := by
    let m : pullback q h ⟶ pullback fq fh :=
      pullback.map q h fq fh X.isoSpec.hom U.isoSpec.hom Q.isoSpec.hom hq hh
    have : IsIso m := by dsimp [m]; infer_instance
    have e : pullback.fst fq fh = inv m ≫ pullback.fst q h ≫ X.isoSpec.hom := by
      rw [IsIso.eq_inv_comp]
      simp [m]
    rw [e]
    infer_instance
  have hA : Algebra.Etale Γ(X, ⊤) (Γ(X, ⊤) ⊗[Γ(Q, ⊤)] Γ(U, ⊤)) := by
    have h1 : Etale (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := Γ(Q, ⊤)) (A := Γ(X, ⊤)) (B := Γ(U, ⊤))))) := by
      rw [← pullbackSpecIso_inv_fst]
      infer_instance
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h1)
  let rl : Γ(X, ⊤) →ₗ[Γ(Q, ⊤)] Γ(Q, ⊤) :=
    { toFun := r
      map_add' := r.map_add
      map_smul' := fun a b => hr a b }
  have : Algebra.FormallyEtale Γ(Q, ⊤) Γ(U, ⊤) := formallyEtale_of_split_baseChange rl hr1
  have : Algebra.Etale Γ(Q, ⊤) Γ(U, ⊤) := ⟨this, hfp⟩
  have h1 : Etale fh :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr this)
  have e : h = U.isoSpec.hom ≫ fh ≫ Q.isoSpec.inv := by
    rw [← Category.assoc, ← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end HodgeAtoms

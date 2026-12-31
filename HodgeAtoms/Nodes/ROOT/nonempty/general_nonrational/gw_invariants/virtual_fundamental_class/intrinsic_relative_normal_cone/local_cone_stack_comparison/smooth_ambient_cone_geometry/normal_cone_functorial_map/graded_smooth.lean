module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import Mathlib.RingTheory.Smooth.Flat
import StacksFrontier.AlgebraicGeometry.FormalSpace.SpectrumEssentiallySurjective
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.gr_etale_graded_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.graded_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.graded_polynomial

/-!
# The graded map along a smooth ring map is smooth and surjective on spectra

Let `φ : A → B` be standard smooth, `I ⊆ A`, `J ⊆ B` with `φ I ⊆ J` and `A ⧸ I → B ⧸ J` étale.
Then `gr_J B` is a polynomial ring over `gr_I A ⊗[A ⧸ I] (B ⧸ J)`.
-/

public section

open TensorProduct CategoryTheory MvPolynomial

universe u

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

attribute [-instance] Stacks.grModuleModuleSJ Stacks.grPieceModuleSJ in
/-- **The graded map along a smooth map.** For a standard smooth `φ : A → B` with `φ I ⊆ J` and
`A ⧸ I → B ⧸ J` étale, there are a pushout `T` of `gr_I A ← A ⧸ I → B ⧸ J` and a ring map
`g : T → gr_J B`, equal to the graded map of `φ` on `gr_I A` and to the degree-zero inclusion on
`B ⧸ J`, which is smooth and admits a retraction. -/
theorem exists_smooth_associatedGraded_tensorMap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.IsStandardSmooth) (I : Ideal A) (J : Ideal B) (hIJ : I ≤ J.comap φ)
    (het : (Ideal.quotientMap J φ hIJ).Etale) :
    ∃ (T : Type u) (_ : CommRing T) (l : I.AssociatedGraded →+* T) (r : B ⧸ J →+* T)
      (g : T →+* J.AssociatedGraded),
      IsPushout
        (CommRingCat.ofHom (R := A ⧸ I) (S := I.AssociatedGraded)
          (algebraMap (A ⧸ I) I.AssociatedGraded))
        (CommRingCat.ofHom (Ideal.quotientMap J φ hIJ))
        (CommRingCat.ofHom (R := I.AssociatedGraded) (S := T) l)
        (CommRingCat.ofHom (R := B ⧸ J) (S := T) r) ∧
      (∀ x : I.AssociatedGraded, g (l x) = Ideal.AssociatedGraded.map φ hIJ x) ∧
      (∀ d : B ⧸ J, g (r d) = algebraMap (B ⧸ J) J.AssociatedGraded d) ∧
      RingHom.Smooth (R := T) (S := J.AssociatedGraded) g ∧
      ∃ s : J.AssociatedGraded →+* T, s.comp g = RingHom.id _ := by
  letI : Algebra (A ⧸ I) (B ⧸ J) := (Ideal.quotientMap J φ hIJ).toAlgebra
  have halg : ∀ a : A, algebraMap (A ⧸ I) (B ⧸ J) (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk J (φ a) := fun _ => rfl
  letI : CommRing (I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J)) :=
    Algebra.TensorProduct.instCommRing (R := A ⧸ I) (A := I.AssociatedGraded) (B := B ⧸ J)
  classical
  obtain ⟨n, gX, hgX, hgXet⟩ := hφ.exists_etale_mvPolynomial
  obtain ⟨A₁, _, f, hf, e₁, he₁⟩ :=
    Stacks.AlgebraicGeometry.FormalSpace.exists_etale_lift_of_quotient_etale I
      (Ideal.quotientMap J φ hIJ) het
  let J₁ : Ideal A₁ := I.map f
  letI : Algebra A B := φ.toAlgebra
  letI : Algebra A A₁ := f.toAlgebra
  haveI : Algebra.Etale A A₁ := hf
  haveI : Module.Flat A A₁ := inferInstance
  -- The base change `S = B ⊗[A] A₁`.
  set jB : B →+* B ⊗[A] A₁ := Algebra.TensorProduct.includeLeftRingHom with hjB
  set jA : A₁ →+* B ⊗[A] A₁ := (Algebra.TensorProduct.includeRight :
    A₁ →ₐ[A] B ⊗[A] A₁).toRingHom with hjA
  have hjAB : ∀ a : A, jA (f a) = jB (φ a) := fun a =>
    ((Algebra.TensorProduct.includeRight : A₁ →ₐ[A] B ⊗[A] A₁).commutes a).trans
      (Algebra.TensorProduct.algebraMap_apply a).symm.symm
  have hcob : (RingHom.toMorphismProperty RingHom.Etale).IsStableUnderCobaseChange :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff).mpr
      RingHom.Etale.isStableUnderBaseChange
  have outer : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom f) (CommRingCat.ofHom jB)
      (CommRingCat.ofHom jA) := CommRingCat.isPushout_tensorProduct A B A₁
  have hjBet : jB.Etale :=
    hcob.of_isPushout outer (show (RingHom.toMorphismProperty RingHom.Etale)
      (CommRingCat.ofHom f) from hf)
  -- The polynomial ring over `A₁` is étale over `S` after a translation.
  set h₀ : MvPolynomial (Fin n) A₁ →+* B ⊗[A] A₁ := eval₂Hom jA (fun i => jB (gX (X i))) with hh₀
  have right : IsPushout (CommRingCat.ofHom gX)
      (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) f)) (CommRingCat.ofHom jB)
      (CommRingCat.ofHom h₀) := by
    have left : IsPushout (CommRingCat.ofHom (C : A →+* MvPolynomial (Fin n) A))
        (CommRingCat.ofHom f) (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) f))
        (CommRingCat.ofHom (C : A₁ →+* MvPolynomial (Fin n) A₁)) :=
      (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map f (Fin n)).flip
    refine IsPushout.of_left ?_ ?_ left
    · have e1 : CommRingCat.ofHom (C : A →+* MvPolynomial (Fin n) A) ≫ CommRingCat.ofHom gX =
          CommRingCat.ofHom φ := by
        rw [← CommRingCat.ofHom_comp, hgX]
      have e2 : CommRingCat.ofHom (C : A₁ →+* MvPolynomial (Fin n) A₁) ≫ CommRingCat.ofHom h₀ =
          CommRingCat.ofHom jA := by
        rw [← CommRingCat.ofHom_comp]
        congr 1
        exact eval₂Hom_comp_C _ _
      rw [e1, e2]
      exact outer
    · rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, map_C, h₀, eval₂Hom_C]
        rw [show gX (C a) = φ a from RingHom.congr_fun hgX a, hjAB]
      · intro i
        simp only [RingHom.comp_apply, map_X, h₀, eval₂Hom_X']
  have h₀et : h₀.Etale :=
    hcob.of_isPushout right.flip (show (RingHom.toMorphismProperty RingHom.Etale)
      (CommRingCat.ofHom gX) from hgXet)
  -- Residues of the variables, lifted to `A₁`.
  have ha : ∀ i : Fin n, ∃ a : A₁, e₁ (Ideal.Quotient.mk J₁ a) =
      Ideal.Quotient.mk J (gX (X i)) := by
    intro i
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e₁.symm (Ideal.Quotient.mk J (gX (X i))))
    exact ⟨a, by rw [ha, RingEquiv.apply_symm_apply]⟩
  choose a ha using ha
  let τ : MvPolynomial (Fin n) A₁ →+* MvPolynomial (Fin n) A₁ :=
    eval₂Hom C (fun i => X i - C (a i))
  let τ' : MvPolynomial (Fin n) A₁ →+* MvPolynomial (Fin n) A₁ :=
    eval₂Hom C (fun i => X i + C (a i))
  let τe : MvPolynomial (Fin n) A₁ ≃+* MvPolynomial (Fin n) A₁ :=
    RingEquiv.ofRingHom τ τ'
      (by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [τ, τ']
        · intro i; simp [τ, τ'])
      (by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [τ, τ']
        · intro i; simp [τ, τ'])
  set h : MvPolynomial (Fin n) A₁ →+* B ⊗[A] A₁ := h₀.comp τ with hh
  have het' : h.Etale := RingHom.Etale.respectsIso.2 h₀ τe h₀et
  have hhC : ∀ c, h (C c) = jA c := by
    intro c
    simp [h, h₀, τ]
  have hhX : ∀ i, h (X i) = jB (gX (X i)) - jA (a i) := by
    intro i
    simp [h, h₀, τ]
  -- The residue map `S → B ⧸ J`.
  have he₁' : ∀ c : A, e₁ (Ideal.Quotient.mk J₁ (f c)) = Ideal.Quotient.mk J (φ c) := by
    intro c
    have := RingHom.congr_fun he₁ (Ideal.Quotient.mk I c)
    simpa using this
  let q₁ : A₁ →ₐ[A] B ⧸ J :=
    { e₁.toRingHom.comp (Ideal.Quotient.mk J₁) with
      commutes' := fun c => he₁' c }
  let q : B ⊗[A] A₁ →ₐ[A] B ⧸ J :=
    Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ A J) q₁ (fun x y => Commute.all _ _)
  have hqB : ∀ b, q (jB b) = Ideal.Quotient.mk J b := by
    intro b
    show q (b ⊗ₜ 1) = _
    simp [q]
  have hqA : ∀ c, q (jA c) = e₁ (Ideal.Quotient.mk J₁ c) := by
    intro c
    show q (1 ⊗ₜ c) = _
    simp [q, q₁]
  set M : Ideal (B ⊗[A] A₁) := RingHom.ker q with hM
  have hJM : J ≤ M.comap jB := by
    intro b hb
    rw [Ideal.mem_comap, hM, RingHom.mem_ker, hqB, Ideal.Quotient.eq_zero_iff_mem]
    exact hb
  have hbB : Function.Bijective (Ideal.quotientMap M jB hJM) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, hM, RingHom.mem_ker, hqB] at hx
      exact hx
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (q s)
      refine ⟨Ideal.Quotient.mk J b, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hM, RingHom.mem_ker,
        map_sub, hqB, hb, sub_self]
  -- The ideal `K = J₁ + (X)` of `A₁[X]`.
  set K : Ideal (MvPolynomial (Fin n) A₁) :=
    J₁.map (C : A₁ →+* MvPolynomial (Fin n) A₁) ⊔ idealOfVars (Fin n) A₁ with hK
  have hmemK : ∀ p, p ∈ K ↔ constantCoeff p ∈ J₁ := by
    intro p
    have := mem_sup_idealOfVars_pow_iff J₁ 1 p
    rw [pow_one, ← hK] at this
    rw [this, constantCoeff_eq]
    constructor
    · intro hp
      simpa using hp 0
    · intro hp d
      rcases Nat.eq_zero_or_pos d.degree with hd | hd
      · rw [hd, Nat.sub_zero, pow_one]
        rw [Finsupp.degree_eq_zero_iff] at hd
        rwa [hd]
      · rw [Nat.sub_eq_zero_of_le hd, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
  have hqh : ∀ p, q (h p) = e₁ (Ideal.Quotient.mk J₁ (constantCoeff p)) := by
    have : (q.toRingHom.comp h) =
        (e₁.toRingHom.comp (Ideal.Quotient.mk J₁)).comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, hhC, constantCoeff_C]
        exact hqA c
      · intro i
        simp only [RingHom.comp_apply, hhX, constantCoeff_X, map_zero]
        show q (jB (gX (X i)) - jA (a i)) = 0
        rw [map_sub, hqB, hqA, ha, sub_self]
    exact fun p => RingHom.congr_fun this p
  have hKM : K ≤ M.comap h := by
    intro p hp
    rw [Ideal.mem_comap, hM, RingHom.mem_ker, hqh,
      Ideal.Quotient.eq_zero_iff_mem.mpr ((hmemK p).mp hp), map_zero]
  have hbP : Function.Bijective (Ideal.quotientMap M h hKM) := by
    constructor
    · intro x y hxy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
        ← map_sub, hM, RingHom.mem_ker, hqh, map_eq_zero_iff e₁ e₁.injective,
        Ideal.Quotient.eq_zero_iff_mem] at hxy
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ((hmemK _).mpr hxy)
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e₁.symm (q s))
      refine ⟨Ideal.Quotient.mk K (C c), ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hM, RingHom.mem_ker,
        map_sub, hqh, constantCoeff_C, hc, RingEquiv.apply_symm_apply, sub_self]
  have hαB := etale_associatedGraded_map_bijective jB hjBet hJM hbB
  have hαP := etale_associatedGraded_map_bijective h het' hKM hbP
  -- The polynomial description of `gr_K (A₁[X])`.
  have hCK : J₁ ≤ K.comap (C : A₁ →+* MvPolynomial (Fin n) A₁) := fun c hc =>
    (hmemK _).mpr (by simpa using hc)
  have hXK : ∀ i : Fin n, (X i : MvPolynomial (Fin n) A₁) ∈ K ^ 1 := fun i => by
    rw [pow_one]
    exact (hmemK _).mpr (by simp)
  set Φ : MvPolynomial (Fin n) J₁.AssociatedGraded →+* K.AssociatedGraded :=
    eval₂Hom (Ideal.AssociatedGraded.map C hCK)
      (fun i => Ideal.AssociatedGraded.mk K 1 ⟨X i, hXK i⟩) with hΦdef
  have hΦC : ∀ x, Φ (C x) = Ideal.AssociatedGraded.map C hCK x := fun x => eval₂Hom_C _ _ _
  have hΦ : Function.Bijective Φ :=
    mvPolynomial_associatedGraded_bijective J₁ K hK hCK hXK Φ hΦC (fun i => eval₂Hom_X' _ _ _)
  -- Flat base change for `gr_{J₁} A₁`.
  have hIJ₁ : I ≤ J₁.comap f := Ideal.le_comap_map
  letI : Algebra (A ⧸ I) (A₁ ⧸ J₁) := (Ideal.quotientMap J₁ f hIJ₁).toAlgebra
  haveI : IsScalarTower A (A ⧸ I) (A₁ ⧸ J₁) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (A ⧸ I) J₁.AssociatedGraded :=
    @RingHom.toAlgebra (A ⧸ I) J₁.AssociatedGraded _ _
      ((algebraMap (A₁ ⧸ J₁) J₁.AssociatedGraded).comp (algebraMap (A ⧸ I) (A₁ ⧸ J₁)))
  haveI : IsScalarTower (A ⧸ I) (A₁ ⧸ J₁) J₁.AssociatedGraded :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CommRing (I.AssociatedGraded ⊗[A ⧸ I] (A₁ ⧸ J₁)) :=
    Algebra.TensorProduct.instCommRing (R := A ⧸ I) (A := I.AssociatedGraded) (B := A₁ ⧸ J₁)
  let γ₁ : I.AssociatedGraded →ₐ[A ⧸ I] J₁.AssociatedGraded :=
    { Ideal.AssociatedGraded.map f hIJ₁ with
      commutes' := fun r => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
        show Ideal.AssociatedGraded.map f hIJ₁
            (algebraMap (A ⧸ I) I.AssociatedGraded (Ideal.Quotient.mk I c)) =
          algebraMap (A₁ ⧸ J₁) J₁.AssociatedGraded (Ideal.Quotient.mk J₁ (f c))
        rw [Ideal.AssociatedGraded.algebraMap_quotient_mk,
          Ideal.AssociatedGraded.algebraMap_quotient_mk,
          Ideal.AssociatedGraded.map_algebraMap] }
  let γ : I.AssociatedGraded ⊗[A ⧸ I] (A₁ ⧸ J₁) →ₐ[A ⧸ I] J₁.AssociatedGraded :=
    Algebra.TensorProduct.lift γ₁ (IsScalarTower.toAlgHom (A ⧸ I) (A₁ ⧸ J₁) J₁.AssociatedGraded)
      (fun x y => mul_comm (γ₁ x) _)
  have hγ₁ : ∀ x, γ (x ⊗ₜ 1) = Ideal.AssociatedGraded.map f hIJ₁ x := by
    intro x
    exact (Algebra.TensorProduct.lift_tmul _ _ _ x 1).trans
      ((congrArg (γ₁ x * ·) (map_one _)).trans (mul_one _))
  have hγ₂ : ∀ d, γ (1 ⊗ₜ d) = algebraMap (A₁ ⧸ J₁) J₁.AssociatedGraded d := by
    intro d
    exact (Algebra.TensorProduct.lift_tmul _ _ _ 1 d).trans
      ((congrArg (· * IsScalarTower.toAlgHom (A ⧸ I) (A₁ ⧸ J₁) J₁.AssociatedGraded d)
        (map_one γ₁)).trans (one_mul _))
  have hγ : Function.Bijective γ :=
    flat_associatedGraded_bijective (A := A) (S := A₁) I J₁ rfl hIJ₁ γ.toRingHom hγ₁ hγ₂
  -- Transport the coefficients to `B ⧸ J`.
  let e₁a : (A₁ ⧸ J₁) ≃ₐ[A ⧸ I] (B ⧸ J) :=
    AlgEquiv.ofBijective
      ({ e₁.toRingHom with
          commutes' := fun r => by
            obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
            show e₁ (algebraMap (A ⧸ I) (A₁ ⧸ J₁) (Ideal.Quotient.mk I c)) = _
            rw [halg]
            exact he₁' c } : (A₁ ⧸ J₁) →ₐ[A ⧸ I] (B ⧸ J))
      e₁.bijective
  let t : I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J) ≃ₐ[A ⧸ I]
      I.AssociatedGraded ⊗[A ⧸ I] (A₁ ⧸ J₁) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e₁a.symm
  let c : I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J) ≃+* J₁.AssociatedGraded :=
    t.toRingEquiv.trans (RingEquiv.ofBijective γ.toRingHom hγ)
  let E : MvPolynomial (Fin n) (I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J)) ≃+* J.AssociatedGraded :=
    (MvPolynomial.mapEquiv (Fin n) c).trans <|
      (RingEquiv.ofBijective Φ hΦ).trans <|
        (RingEquiv.ofBijective (Ideal.AssociatedGraded.map h hKM) hαP).trans
          (RingEquiv.ofBijective (Ideal.AssociatedGraded.map jB hJM) hαB).symm
  set g : I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J) →+* J.AssociatedGraded :=
    E.toRingHom.comp C with hg
  have hE : ∀ z, Ideal.AssociatedGraded.map jB hJM (g z) =
      Ideal.AssociatedGraded.map h hKM (Ideal.AssociatedGraded.map C hCK (c z)) := by
    intro z
    have h1 : g z = (RingEquiv.ofBijective (Ideal.AssociatedGraded.map jB hJM) hαB).symm
        (Ideal.AssociatedGraded.map h hKM (Φ (MvPolynomial.mapEquiv (Fin n) c (C z)))) := rfl
    have h2 : MvPolynomial.mapEquiv (Fin n) c (C z) = C (c z) := by
      simp [MvPolynomial.mapEquiv_apply]
    rw [h1, h2, hΦC]
    exact RingEquiv.apply_symm_apply
      (RingEquiv.ofBijective (Ideal.AssociatedGraded.map jB hJM) hαB) _
  refine ⟨I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J), inferInstance,
    Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.includeRight.toRingHom, g,
    CommRingCat.isPushout_tensorProduct (A ⧸ I) I.AssociatedGraded (B ⧸ J),
    fun x => ?_, fun d => ?_, ?_, ?_⟩
  · apply hαB.1
    have hc : c (Algebra.TensorProduct.includeLeftRingHom x) =
        Ideal.AssociatedGraded.map f hIJ₁ x := by
      show γ (t (x ⊗ₜ 1)) = _
      rw [show t (x ⊗ₜ 1) = x ⊗ₜ 1 by simp [t]]
      exact hγ₁ x
    rw [hE, hc]
    have hcomp : (h.comp C).comp f = jB.comp φ := by
      ext r
      simp only [RingHom.comp_apply, hhC, hjAB]
    have h1 : I ≤ M.comap ((h.comp C).comp f) := fun r hr =>
      hKM (hCK (hIJ₁ hr))
    have h2 : I ≤ M.comap (jB.comp φ) := fun r hr => hJM (hIJ hr)
    have h3 : J₁ ≤ M.comap (h.comp C) := fun r hr => hKM (hCK hr)
    have lhs : (Ideal.AssociatedGraded.map h hKM).comp
          ((Ideal.AssociatedGraded.map C hCK).comp (Ideal.AssociatedGraded.map f hIJ₁)) =
        (Ideal.AssociatedGraded.map jB hJM).comp (Ideal.AssociatedGraded.map φ hIJ) := by
      rw [← RingHom.comp_assoc, Ideal.AssociatedGraded.map_comp h C hKM hCK h3,
        Ideal.AssociatedGraded.map_comp (h.comp C) f h3 hIJ₁ h1,
        Ideal.AssociatedGraded.map_comp jB φ hJM hIJ h2]
      congr 1
    exact RingHom.congr_fun lhs x
  · apply hαB.1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective (e₁.symm (Ideal.Quotient.mk J b))
    have hc : c (Algebra.TensorProduct.includeRight.toRingHom (Ideal.Quotient.mk J b)) =
        algebraMap A₁ J₁.AssociatedGraded c₀ := by
      show γ (t (1 ⊗ₜ Ideal.Quotient.mk J b)) = _
      rw [show t (1 ⊗ₜ Ideal.Quotient.mk J b) = 1 ⊗ₜ Ideal.Quotient.mk J₁ c₀ by
        simp only [t, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq]
        exact congrArg (fun w => (1 : I.AssociatedGraded) ⊗ₜ[A ⧸ I] w)
          (e₁a.symm_apply_eq.mpr (by
            show Ideal.Quotient.mk J b = e₁ (Ideal.Quotient.mk J₁ c₀)
            rw [hc₀, e₁.apply_symm_apply]))]
      rw [hγ₂, Ideal.AssociatedGraded.algebraMap_quotient_mk]
    rw [hE, hc, Ideal.AssociatedGraded.map_algebraMap, Ideal.AssociatedGraded.map_algebraMap,
      Ideal.AssociatedGraded.algebraMap_quotient_mk, Ideal.AssociatedGraded.map_algebraMap,
      hhC]
    refine (Ideal.AssociatedGraded.algebraMap_quotient_mk _).symm.trans
      ((congrArg _ ?_).trans (Ideal.AssociatedGraded.algebraMap_quotient_mk _))
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, hM, RingHom.mem_ker, map_sub, hqA, hqB, hc₀,
      RingEquiv.apply_symm_apply, sub_self]
  · have hC : (C : I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J) →+*
        MvPolynomial (Fin n) (I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J))).Smooth := by
      rw [← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
      infer_instance
    exact RingHom.Smooth.respectsIso.1 (R := I.AssociatedGraded ⊗[A ⧸ I] (B ⧸ J))
      (T := J.AssociatedGraded) C E hC
  · refine ⟨(eval₂Hom (RingHom.id _) (fun _ => 0)).comp E.symm.toRingHom,
      RingHom.ext fun z => ?_⟩
    show eval₂Hom (RingHom.id _) (fun _ => 0) (E.symm (E (C z))) = z
    rw [E.symm_apply_apply, eval₂Hom_C]
    rfl

end HodgeAtoms.Stack.SmoothAmbientConeGeometry

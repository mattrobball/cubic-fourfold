module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

open CategoryTheory Limits MvPolynomial HomogeneousLocalization in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Relative projective space over any scheme is smooth of its relative dimension. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension"]
theorem projective_space_smooth_relative_dimension (n : ℕ) {T : Scheme.{0}} :
    SmoothOfRelativeDimension n (ProjectiveSpace.toBase (Fin (n + 1)) T) := by
  -- The variables are homogeneous of degree one.
  have hX : ∀ {R : Type} [CommRing R] (j : Fin (n + 1)),
      (X j : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R 1 :=
    fun j => (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ j)
  have hXs : ∀ {R : Type} [CommRing R] (j : Fin (n + 1)),
      (X j : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R (1 • 1) := by
    intro R _ j
    simpa using hX j
  -- Each standard chart `D₊(X i)` is a polynomial ring in `n` variables over the
  -- degree-zero ring, so its structure map is standard smooth of relative dimension `n`.
  have chart : ∀ (R : Type) [CommRing R] (i : Fin (n + 1)),
      (fromZeroRingHom (homogeneousSubmodule (Fin (n + 1)) R)
        (Submonoid.powers (X i))).IsStandardSmoothOfRelativeDimension n := by
    intro R _ i
    -- dehomogenization at `X i`
    let D : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
      eval₂Hom C (Fin.insertNth (α := fun _ => MvPolynomial (Fin n) R) i 1 X)
    have hD : D (X i) = 1 := by simp [D]
    have hDu : IsUnit (D (X i)) := hD ▸ isUnit_one
    let L : Localization.Away (X i : MvPolynomial (Fin (n + 1)) R) →+* MvPolynomial (Fin n) R :=
      IsLocalization.Away.lift (X i : MvPolynomial (Fin (n + 1)) R) hDu
    let ψ : Away (homogeneousSubmodule (Fin (n + 1)) R) (X i) →+* MvPolynomial (Fin n) R :=
      L.comp (algebraMap _ (Localization.Away (X i : MvPolynomial (Fin (n + 1)) R)))
    let c : R →+* Away (homogeneousSubmodule (Fin (n + 1)) R) (X i) :=
      (fromZeroRingHom _ _).comp (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R).symm.toRingHom
    let φ : MvPolynomial (Fin n) R →+* Away (homogeneousSubmodule (Fin (n + 1)) R) (X i) :=
      eval₂Hom c (fun k => Away.mk _ (hX i) 1 (X (i.succAbove k)) (hXs (i.succAbove k)))
    have hv : ∀ f : homogeneousSubmodule (Fin (n + 1)) R 0,
        (fromZeroRingHom (homogeneousSubmodule (Fin (n + 1)) R)
          (Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) R)) f).val =
          Localization.mk (f : MvPolynomial (Fin (n + 1)) R) 1 := fun _ => rfl
    have hLa : ∀ a : MvPolynomial (Fin (n + 1)) R, L (algebraMap _ _ a) = D a :=
      fun _ => IsLocalization.lift_eq _ _
    have hLmk : ∀ (a : MvPolynomial (Fin (n + 1)) R)
        (t : Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) R)),
        L (Localization.mk a t) = D a := by
      intro a t
      have ht : D (t : MvPolynomial (Fin (n + 1)) R) = 1 := by
        obtain ⟨k, hk⟩ := t.2
        rw [← hk, map_pow, hD, one_pow]
      have h : Localization.mk a t *
          algebraMap (MvPolynomial (Fin (n + 1)) R)
            (Localization.Away (X i : MvPolynomial (Fin (n + 1)) R))
            (t : MvPolynomial (Fin (n + 1)) R) = algebraMap _ _ a := by
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec _ _ _
      have := congrArg L h
      rw [map_mul, hLa, hLa, ht, mul_one] at this
      exact this
    -- `ψ ∘ φ = id`
    have hψφ : ψ.comp φ = RingHom.id (MvPolynomial (Fin n) R) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, φ, c, coe_eval₂Hom, eval₂_C, ψ, RingHom.id_apply]
        rw [HomogeneousLocalization.algebraMap_apply, hv, hLmk]
        exact (by simp [D] : D (C r : MvPolynomial (Fin (n + 1)) R) = C r)
      · intro k
        simp only [RingHom.comp_apply, φ, coe_eval₂Hom, eval₂_X, ψ, RingHom.id_apply,
          HomogeneousLocalization.algebraMap_apply, Away.val_mk]
        rw [hLmk]
        simp [D]
    have hφD : ∀ j : Fin (n + 1), φ (D (X j : MvPolynomial (Fin (n + 1)) R)) =
        Away.mk _ (hX i) 1 (X j) (hXs j) := by
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · rw [hD, map_one]
        apply HomogeneousLocalization.val_injective
        rw [Away.val_mk, HomogeneousLocalization.val_one, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      · simp [D, φ]
    have hadj : Algebra.adjoin (homogeneousSubmodule (Fin (n + 1)) R 0)
        (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) = ⊤ := by
      refine eq_top_iff.2 fun p _ => ?_
      induction p using MvPolynomial.induction_on with
      | C c =>
        exact Subalgebra.algebraMap_mem _
          (⟨C c, (mem_homogeneousSubmodule 0 _).2 (isHomogeneous_C _ c)⟩ :
            homogeneousSubmodule (Fin (n + 1)) R 0)
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p j hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨j, rfl⟩)
    -- `φ ∘ ψ = id`, checked on the module generators `∏ X_j ^ a_j / X_i ^ a`
    have hφψ : φ.comp ψ = RingHom.id (Away (homogeneousSubmodule (Fin (n + 1)) R) (X i)) := by
      refine RingHom.ext fun x => ?_
      have hx : x ∈ (⊤ : Submodule (homogeneousSubmodule (Fin (n + 1)) R 0)
          (Away (homogeneousSubmodule (Fin (n + 1)) R) (X i))) := trivial
      rw [← Away.span_mk_prod_pow_eq_top (hX i) (fun j => X j) hadj
        (fun _ => 1) (fun j => hX j)] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ai, hai, rfl⟩ := hy
        simp only [RingHom.comp_apply, RingHom.id_apply, ψ,
          HomogeneousLocalization.algebraMap_apply, Away.val_mk]
        rw [hLmk, map_prod, map_prod]
        simp only [map_pow, hφD]
        apply (show Function.Injective
          (algebraMap (Away (homogeneousSubmodule (Fin (n + 1)) R) (X i))
            (Localization.Away (X i : MvPolynomial (Fin (n + 1)) R))) from val_injective _)
        simp only [map_prod, map_pow]
        simp only [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_pow,
          Localization.mk_prod]
        congr 1
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, pow_one, Finset.prod_pow_eq_pow_sum]
        congr 1
        simpa using hai
      | zero => simp
      | add y z _ _ hy hz =>
        simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at *
        rw [hy, hz]
      | smul r y _ hy =>
        simp only [RingHom.comp_apply, RingHom.id_apply] at *
        rw [Algebra.smul_def, map_mul, map_mul, hy, HomogeneousLocalization.algebraMap_eq]
        congr 1
        rw [← (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R).symm_apply_apply r]
        have h := congrArg (fun f => f (C (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R r))) hψφ
        simp only [RingHom.comp_apply, RingHom.id_apply] at h
        have hc : fromZeroRingHom _ _ ((ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R).symm
            (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R r)) =
            φ (C (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R r)) := by
          simp [φ, c]
        rw [hc, h]
    let e : MvPolynomial (Fin n) R ≃+* Away (homogeneousSubmodule (Fin (n + 1)) R) (X i) :=
      RingEquiv.ofRingHom φ ψ hφψ hψφ
    have heq : fromZeroRingHom (homogeneousSubmodule (Fin (n + 1)) R) (Submonoid.powers (X i)) =
        (e.toRingHom.comp C).comp (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) R).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp [e, φ, c]
    rw [heq]
    apply RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right
    apply RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left
    rw [← MvPolynomial.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    infer_instance
  -- `Proj` of the polynomial ring is covered by these charts.
  have hProj : ∀ (R : Type) [CommRing R],
      SmoothOfRelativeDimension n (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) R)) := by
    intro R _
    have hirr : (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) R)).toIdeal ≤
        Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) := by
      classical
      intro p hp
      rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin (n + 1)) R) p]
      refine Ideal.sum_mem _ fun d _ => ?_
      by_cases hd : d = 0
      · subst hd
        have h0 := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
        rw [GradedRing.proj_apply] at h0
        rw [h0]
        exact zero_mem _
      · have hq : ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) R) p d :
            MvPolynomial (Fin (n + 1)) R)).IsHomogeneous d :=
          (mem_homogeneousSubmodule d _).1 (SetLike.coe_mem _)
        rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
        intro m hm
        have hw := hq (MvPolynomial.mem_support_iff.mp hm)
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hd (by simpa using hw.symm)
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
        exact ⟨j, Set.mem_univ j, Finsupp.mem_support_iff.mp hj⟩
    let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan (homogeneousSubmodule (Fin (n + 1)) R)
      (fun j => (X j : MvPolynomial (Fin (n + 1)) R)) (m := fun _ => 1) (fun j => hX j)
      (fun _ => one_pos) hirr
    have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) :=
      HasRingHomProperty.instIsZariskiLocalAtSource
        (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension n) 𝒰.openCover]
    intro j
    change SmoothOfRelativeDimension n (Proj.awayι _ _ (hX j) one_pos ≫ Proj.toSpecZero _)
    rw [Proj.awayι_toSpecZero, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      (chart R j)
  -- The degree-zero ring of `ℤ[x₀, …, xₙ]` is terminal, and projective space over `T`
  -- is the base change.
  have hterminal : IsTerminal (Spec (CommRingCat.of
      (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ) 0))) :=
    IsTerminal.ofIso specULiftZIsTerminal
      (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) (ULift.{0} ℤ)).toCommRingCatIso.op)
  have := isIso_of_isTerminal hterminal terminalIsTerminal (terminal.from _)
  have h1 : SmoothOfRelativeDimension n
      (terminal.from (Proj (homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ)))) := by
    have h0 := hProj (ULift.{0} ℤ)
    rw [← terminal.comp_from (Proj.toSpecZero _)]
    exact smoothOfRelativeDimension_comp (n := n) (m := 0) _ _
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback
    (IsPullback.of_hasPullback _ _).flip h1

end HodgeAtoms

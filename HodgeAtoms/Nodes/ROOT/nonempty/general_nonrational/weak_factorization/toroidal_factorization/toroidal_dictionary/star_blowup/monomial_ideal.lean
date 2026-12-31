module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# The positive monomial ideal of a regular cone

For a regular cone `σ` in an integral lattice, the ideal spanned by the monomials positive on
some ray of a finite set `A` of rays is prime, and the quotient of the coordinate ring by it is
smooth over `ℂ`: in regular coordinates it is the polynomial ring in the ray coordinates outside
`A` tensored with a torus.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric TopologicalSpace

open scoped TensorProduct

namespace HodgeAtoms

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The ideal of the coordinate ring of the chart of `σ` spanned by the monomials which are positive
on the primitive generator of some ray in `A`. -/
noncomputable def positiveMonomialIdeal (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (A : Finset (ToricRay σ)) : Ideal (affineCoordinateRing hi σ) :=
  Ideal.span {y | ∃ m : dualSemigroup hi σ,
    (∃ ρ ∈ A, 0 < (m : N →+ ℤ) (primitiveGenerator hi hσ ρ)) ∧
      y = MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)}

/-- The positive monomial ideal is spanned by the monomials positive on some ray in `A`. -/
theorem positiveMonomialIdeal_eq_span (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (A : Finset (ToricRay σ)) :
    positiveMonomialIdeal hi hσ A = Ideal.span {y | ∃ m : dualSemigroup hi σ,
      (∃ ρ ∈ A, 0 < (m : N →+ ℤ) (primitiveGenerator hi hσ ρ)) ∧
        y = MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)} := by
  unfold positiveMonomialIdeal
  rfl

/-- For a regular cone `σ` and a finite set `A` of its rays, the positive monomial ideal is
prime and its quotient is a smooth `ℂ`-algebra. -/
theorem positiveMonomialIdeal_isPrime_and_smooth (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) (A : Finset (ToricRay σ)) :
    (positiveMonomialIdeal hi hσ.toIsToricCone A).IsPrime ∧
      Algebra.Smooth ℂ (affineCoordinateRing hi σ ⧸ positiveMonomialIdeal hi hσ.toIsToricCone A) := by
  classical
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  have hbρ : ∀ ρ : ToricRay σ, b (Sum.inl ρ) = primitiveGenerator hi hσ.toIsToricCone ρ :=
    fun ρ => (hb ρ).eq_primitiveGenerator hi hσ.toIsToricCone
  have hnonneg : ∀ (m : dualSemigroup hi σ) (ρ : ToricRay σ),
      0 ≤ (m : N →+ ℤ) (primitiveGenerator hi hσ.toIsToricCone ρ) :=
    fun m => (mem_dualSemigroup_iff_of_isPrimitiveGenerator hi hσ.toIsToricCone
      (fun ρ => isPrimitiveGenerator_primitiveGenerator hi hσ.toIsToricCone ρ) (m : N →+ ℤ)).1
      m.property
  let eAdd : dualSemigroup hi σ ≃+ (ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ) :=
    regularDualSemigroupEquiv hi hσ.toIsToricCone hb
  have hcoord : ∀ (m : dualSemigroup hi σ) (ρ : ToricRay σ),
      ((eAdd m).1 ρ : ℤ) = (m : N →+ ℤ) (primitiveGenerator hi hσ.toIsToricCone ρ) := by
    intro m ρ
    have h1 := realCharacter_apply_primitiveGenerator hi hσ.toIsToricCone hb m ρ
    rw [hi.realCharacter_apply] at h1
    show (((regularDualSemigroupEquiv hi hσ.toIsToricCone hb m).1 ρ : ℕ) : ℤ) = _
    exact_mod_cast h1.symm
  let E₁ : affineCoordinateRing hi σ ≃ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))) :=
    MonoidAlgebra.domCongr ℂ ℂ eAdd.toMultiplicative
  have hE₁_single : ∀ (m : dualSemigroup hi σ) (z : ℂ),
      E₁.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd m) z) =
        MonoidAlgebra.single (Multiplicative.ofAdd (eAdd m)) z := by
    intro m z
    show E₁ (MonoidAlgebra.single (Multiplicative.ofAdd m) z) = _
    simp [E₁, MonoidAlgebra.domCongr_single]
  let F : AddSubmonoid ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) :=
    { carrier := {m | ∀ ρ ∈ A, m.1 ρ = 0}
      add_mem' := by
        intro a b ha hb ρ hρ
        simp only [Set.mem_setOf_eq, Prod.fst_add, Finsupp.add_apply, ha ρ hρ, hb ρ hρ, add_zero]
      zero_mem' := by intro ρ hρ; rfl }
  have hFmem : ∀ m : (ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ),
      m ∈ F ↔ ∀ ρ ∈ A, m.1 ρ = 0 := fun m => Iff.rfl
  let g₀ : Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) →
      MonoidAlgebra ℂ (Multiplicative F) := fun g =>
    if h : Multiplicative.toAdd g ∈ F then
      MonoidAlgebra.single (Multiplicative.ofAdd ⟨Multiplicative.toAdd g, h⟩) 1 else 0
  have hg₀mul : ∀ g₁ g₂, g₀ (g₁ * g₂) = g₀ g₁ * g₀ g₂ := by
    intro g₁ g₂
    obtain ⟨m₁, rfl⟩ := Multiplicative.ofAdd.surjective g₁
    obtain ⟨m₂, rfl⟩ := Multiplicative.ofAdd.surjective g₂
    by_cases h₁ : m₁ ∈ F
    · by_cases h₂ : m₂ ∈ F
      · have h12 : m₁ + m₂ ∈ F := F.add_mem h₁ h₂
        simp only [g₀, toAdd_mul, toAdd_ofAdd]
        rw [dif_pos h12, dif_pos h₁, dif_pos h₂, MonoidAlgebra.single_mul_single]
        congr 2
        exact (mul_one (1 : ℂ)).symm
      · have h12 : m₁ + m₂ ∉ F := by
          intro h12
          apply h₂
          rw [hFmem] at h12 ⊢
          intro ρ hρ
          have h3 := h12 ρ hρ
          simp only [Prod.fst_add, Finsupp.add_apply] at h3
          omega
        simp only [g₀, toAdd_mul, toAdd_ofAdd]
        rw [dif_neg h12, dif_pos h₁, dif_neg h₂, mul_zero]
    · have h12 : m₁ + m₂ ∉ F := by
        intro h12
        apply h₁
        rw [hFmem] at h12 ⊢
        intro ρ hρ
        have h3 := h12 ρ hρ
        simp only [Prod.fst_add, Finsupp.add_apply] at h3
        omega
      simp only [g₀, toAdd_mul, toAdd_ofAdd]
      rw [dif_neg h12, dif_neg h₁, zero_mul]
  have hg₀one : g₀ 1 = 1 := by
    have h1 : Multiplicative.toAdd (1 : Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))) ∈ F :=
      F.zero_mem
    simp only [g₀]
    have h2 : (⟨Multiplicative.toAdd (1 : Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))), h1⟩ : F) = 0 :=
      Subtype.ext rfl
    rw [dif_pos h1, MonoidAlgebra.one_def, h2, ofAdd_zero]
  let ψadd : MonoidAlgebra ℂ (Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))) →+
      MonoidAlgebra ℂ (Multiplicative F) :=
    MonoidAlgebra.liftNC (AddMonoidHom.mk' (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)))
      (fun x y => map_add _ x y)) g₀
  have hψadd_single : ∀ (g) (z : ℂ),
      ψadd (MonoidAlgebra.single g z) = algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z * g₀ g :=
    fun g z => MonoidAlgebra.liftNC_single _ _ _ _
  let ψlin : MonoidAlgebra ℂ (Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))) →ₗ[ℂ]
      MonoidAlgebra ℂ (Multiplicative F) :=
    { ψadd with
      map_smul' := by
        intro c x
        show ψadd (c • x) = c • ψadd x
        induction x using MonoidAlgebra.induction with
        | zero => simp
        | single_add g z x _ _ ih =>
          simp only [smul_add, map_add, ih]
          congr 1
          rw [MonoidAlgebra.smul_single, smul_eq_mul, hψadd_single, hψadd_single, map_mul,
            Algebra.smul_def, mul_assoc] }
  have hψlin_single : ∀ (g) (z : ℂ),
      ψlin (MonoidAlgebra.single g z) =
        algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z * g₀ g :=
    fun g z => hψadd_single g z
  have hsingle : ∀ (g) (z : ℂ) (b), ψlin (MonoidAlgebra.single g z * b) =
      ψlin (MonoidAlgebra.single g z) * ψlin b := by
    intro g z b
    induction b using MonoidAlgebra.induction with
    | zero => simp
    | single_add g₂ z₂ b _ _ ih₂ =>
      simp only [mul_add, map_add, ih₂]
      congr 1
      rw [MonoidAlgebra.single_mul_single, hψlin_single, hψlin_single, hψlin_single, hg₀mul,
        map_mul, mul_assoc (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z)
          (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z₂) (g₀ g * g₀ g₂),
        ← mul_assoc (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z₂) (g₀ g) (g₀ g₂),
        Algebra.commutes z₂ (g₀ g),
        mul_assoc (g₀ g) (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z₂) (g₀ g₂),
        ← mul_assoc (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z)
          (g₀ g) (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z₂ * g₀ g₂)]
  have hψ_mul : ∀ a b, ψlin (a * b) = ψlin a * ψlin b := by
    intro a b
    induction a using MonoidAlgebra.induction with
    | zero => simp
    | single_add g z a _ _ ih =>
      simp only [add_mul, map_add, ih, hsingle]
  have hψ_one : ψlin 1 = 1 := by
    rw [MonoidAlgebra.one_def, hψlin_single, hg₀one, map_one, one_mul]
  let ψ : MonoidAlgebra ℂ (Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative F) :=
    { toRingHom :=
        { toFun := ψlin
          map_one' := hψ_one
          map_mul' := hψ_mul
          map_zero' := ψlin.map_zero
          map_add' := ψlin.map_add }
      commutes' := by
        intro r
        show ψlin (algebraMap ℂ _ r) = algebraMap ℂ _ r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ_one, Algebra.algebraMap_eq_smul_one] }
  have hψ_single : ∀ (m : (ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) (z : ℂ),
      ψ (MonoidAlgebra.single (Multiplicative.ofAdd m) z) =
        if h : m ∈ F then MonoidAlgebra.single (Multiplicative.ofAdd ⟨m, h⟩) z else 0 := by
    intro m z
    show ψlin (MonoidAlgebra.single (Multiplicative.ofAdd m) z) = _
    rw [hψlin_single]
    by_cases h : m ∈ F
    · rw [dif_pos h]
      have hg : g₀ (Multiplicative.ofAdd m) =
          MonoidAlgebra.single (Multiplicative.ofAdd ⟨m, h⟩) 1 := by
        simp only [g₀, toAdd_ofAdd]
        rw [dif_pos h]
      rw [hg, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single]
      simp
    · rw [dif_neg h]
      have hg : g₀ (Multiplicative.ofAdd m) = 0 := by
        simp only [g₀, toAdd_ofAdd]
        rw [dif_neg h]
      rw [hg, mul_zero]
  have hψ_coeff : ∀ (f : MonoidAlgebra ℂ (Multiplicative ((ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ))))
      (m : (ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) (hm : m ∈ F),
      (ψlin f).coeff (Multiplicative.ofAdd ⟨m, hm⟩) =
        f.coeff (Multiplicative.ofAdd m) := by
    intro f m hm
    induction f using MonoidAlgebra.induction with
    | zero => simp
    | single_add g z f _ _ ih =>
      rw [map_add]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, hψlin_single]
      obtain ⟨m', rfl⟩ := Multiplicative.ofAdd.surjective g
      by_cases hgm : m' = m
      · subst hgm
        have hg : g₀ (Multiplicative.ofAdd m') =
            MonoidAlgebra.single (Multiplicative.ofAdd ⟨m', hm⟩) (1 : ℂ) := by
          simp only [g₀, toAdd_ofAdd]
          rw [dif_pos hm]
        rw [hg, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          MonoidAlgebra.coeff_smul_apply]
        simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single_apply]
      · have hg0 : (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative F)) z *
            g₀ (Multiplicative.ofAdd m')).coeff (Multiplicative.ofAdd ⟨m, hm⟩) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            MonoidAlgebra.coeff_smul_apply]
          by_cases hm' : m' ∈ F
          · have hg : g₀ (Multiplicative.ofAdd m') =
                MonoidAlgebra.single (Multiplicative.ofAdd ⟨m', hm'⟩) (1 : ℂ) := by
              simp only [g₀, toAdd_ofAdd]
              rw [dif_pos hm']
            rw [hg]
            have hne : (⟨m', hm'⟩ : F) ≠ ⟨m, hm⟩ := fun h => hgm (congrArg Subtype.val h)
            simp [MonoidAlgebra.coeff_single_apply, hne]
          · have hg : g₀ (Multiplicative.ofAdd m') = 0 := by
              simp only [g₀, toAdd_ofAdd]
              rw [dif_neg hm']
            rw [hg]
            simp
        rw [hg0, zero_add]
        simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single_apply, hgm]
  have hker : RingHom.ker ψ.toRingHom =
      Ideal.map E₁.toRingHom (positiveMonomialIdeal hi hσ.toIsToricCone A) := by
    ext f
    simp only [RingHom.mem_ker]
    have hfψ : ψ.toRingHom f = ψlin f := rfl
    rw [hfψ]
    constructor
    · intro hf
      have hcoeff0 : ∀ (m : (ToricRay σ →₀ ℕ) × (Fin l →₀ ℤ)) (hm : m ∈ F),
          f.coeff (Multiplicative.ofAdd m) = 0 := by
        intro m hm
        have h1 := congrArg (fun x : MonoidAlgebra ℂ (Multiplicative F) =>
          x.coeff (Multiplicative.ofAdd ⟨m, hm⟩)) hf
        rw [hψ_coeff f m hm] at h1
        simpa using h1
      rw [← MonoidAlgebra.sum_coeff_single f]
      apply AddSubmonoidClass.finsuppSum_mem
      intro g _
      obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective g
      by_cases hm : m ∈ F
      · rw [hcoeff0 m hm]
        simp
      · obtain ⟨ρ, hρA, hρpos⟩ : ∃ ρ ∈ A, 0 < (eAdd (eAdd.symm m)).1 ρ := by
          by_contra hcon
          push_neg at hcon
          apply hm
          rw [hFmem]
          intro ρ hρ
          have h2 := hcon ρ hρ
          have h3 : (eAdd (eAdd.symm m)).1 ρ = m.1 ρ := by rw [AddEquiv.apply_symm_apply]
          omega
        rw [AddEquiv.apply_symm_apply] at hρpos
        have hgen : MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈
            Ideal.map E₁.toRingHom (positiveMonomialIdeal hi hσ.toIsToricCone A) := by
          have hmem : MonoidAlgebra.single (Multiplicative.ofAdd (eAdd.symm m)) (1 : ℂ) ∈
              positiveMonomialIdeal hi hσ.toIsToricCone A := by
            rw [positiveMonomialIdeal_eq_span]
            apply Ideal.subset_span
            refine ⟨eAdd.symm m, ⟨ρ, hρA, ?_⟩, rfl⟩
            rw [← hcoord (eAdd.symm m) ρ, AddEquiv.apply_symm_apply]
            exact_mod_cast hρpos
          have h4 := Ideal.mem_map_of_mem E₁.toRingHom hmem
          rwa [hE₁_single, AddEquiv.apply_symm_apply] at h4
        have h5 : MonoidAlgebra.single (Multiplicative.ofAdd m)
            (f.coeff (Multiplicative.ofAdd m)) =
            MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) *
              MonoidAlgebra.single 1 (f.coeff (Multiplicative.ofAdd m)) := by
          rw [MonoidAlgebra.single_mul_single, mul_one, one_mul]
        rw [h5]
        apply Ideal.mul_mem_right
        exact hgen
    · intro hf
      have hle : Ideal.map E₁.toRingHom (positiveMonomialIdeal hi hσ.toIsToricCone A) ≤
          RingHom.ker ψ.toRingHom := by
        rw [Ideal.map_le_iff_le_comap, positiveMonomialIdeal_eq_span, Ideal.span_le]
        rintro y ⟨m, ⟨ρ, hρA, hmρ⟩, rfl⟩
        show ψ.toRingHom (E₁.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))) = 0
        rw [hE₁_single]
        have hnotF : eAdd m ∉ F := by
          rw [hFmem]
          push_neg
          refine ⟨ρ, hρA, ?_⟩
          have h1 : ((eAdd m).1 ρ : ℤ) =
              (m : N →+ ℤ) (primitiveGenerator hi hσ.toIsToricCone ρ) := hcoord m ρ
          intro h0
          rw [h0] at h1
          simp at h1
          omega
        show ψ (MonoidAlgebra.single (Multiplicative.ofAdd (eAdd m)) (1 : ℂ)) = 0
        rw [hψ_single, dif_neg hnotF]
      have h6 : f ∈ RingHom.ker ψ.toRingHom := hle hf
      exact h6
  have hψ_surj : Function.Surjective ψ := by
    intro y
    induction y using MonoidAlgebra.induction with
    | zero => exact ⟨0, by simp⟩
    | single_add g z y _ _ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective g
      refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd m.1) z + x, ?_⟩
      rw [map_add, hx, hψ_single, dif_pos m.2]
  let θ : affineCoordinateRing hi σ →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative F) :=
    ψ.comp E₁.toAlgHom
  have hθker : RingHom.ker θ.toRingHom = positiveMonomialIdeal hi hσ.toIsToricCone A := by
    have h1 : RingHom.ker θ.toRingHom =
        (RingHom.ker ψ.toRingHom).comap E₁.toRingHom := by
      ext x
      simp [θ, RingHom.mem_ker, Ideal.mem_comap]
    rw [h1, hker]
    exact Ideal.comap_map_of_bijective E₁.toRingHom E₁.toEquiv.bijective
  have hθsurj : Function.Surjective θ := by
    intro y
    obtain ⟨x, hx⟩ := hψ_surj y
    obtain ⟨z, hz⟩ := E₁.surjective x
    exact ⟨z, by simp [θ, hz, hx]⟩
  let θq : (affineCoordinateRing hi σ ⧸ positiveMonomialIdeal hi hσ.toIsToricCone A) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative F) :=
    Ideal.Quotient.liftₐ _ θ (by
      intro a ha
      show θ a = 0
      have hmem : a ∈ RingHom.ker θ.toRingHom := by
        rw [hθker]
        exact ha
      exact hmem)
  have hθq_mk : ∀ a, θq (Ideal.Quotient.mk _ a) = θ a := by
    intro a
    show Ideal.Quotient.liftₐ _ θ _ (Ideal.Quotient.mk _ a) = θ a
    rw [Ideal.Quotient.liftₐ_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have hθq_bij : Function.Bijective θq := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hθq_mk, hθq_mk] at hxy
      have hmem : a - b ∈ RingHom.ker θ.toRingHom := by
        simp only [RingHom.mem_ker]
        show θ (a - b) = 0
        rw [map_sub, hxy, sub_self]
      rw [hθker] at hmem
      exact (Ideal.Quotient.eq).2 hmem
    · intro y
      obtain ⟨a, ha⟩ := hθsurj y
      exact ⟨Ideal.Quotient.mk _ a, by rw [hθq_mk, ha]⟩
  let eθ : (affineCoordinateRing hi σ ⧸ positiveMonomialIdeal hi hσ.toIsToricCone A) ≃ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative F) :=
    AlgEquiv.ofBijective θq hθq_bij
  haveI : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let eF : F ≃+ (({ρ // ρ ∉ A} →₀ ℕ) × (Fin l →₀ ℤ)) :=
    { toFun := fun m => (Finsupp.subtypeDomain (fun ρ => ρ ∉ A) m.1.1, m.1.2)
      invFun := fun p => ⟨(Finsupp.embDomain (Function.Embedding.subtype (fun ρ => ρ ∉ A)) p.1, p.2), by
        intro ρ hρ
        have hsupp : ρ ∉ (Finsupp.embDomain (Function.Embedding.subtype (fun ρ => ρ ∉ A)) p.1).support := by
          intro hmem
          have h2 : ρ ∈ (Finsupp.embDomain (Function.Embedding.subtype (fun ρ => ρ ∉ A)) p.1).support :=
            hmem
          rw [Finsupp.support_embDomain] at h2
          obtain ⟨⟨ρ', hρ'⟩, -, hρeq⟩ := Finset.mem_map.1 h2
          simp only [Function.Embedding.subtype_apply] at hρeq
          rw [← hρeq] at hρ
          exact hρ' hρ
        exact Finsupp.notMem_support_iff.1 hsupp⟩
      left_inv := by
        intro m
        apply Subtype.ext
        apply Prod.ext
        · ext ρ
          by_cases hρ : ρ ∈ A
          · have hz1 : (Finsupp.embDomain (Function.Embedding.subtype (fun ρ => ρ ∉ A))
                (Finsupp.subtypeDomain (fun ρ => ρ ∉ A) m.1.1)) ρ = 0 := by
              rw [← Finsupp.notMem_support_iff]
              intro hmem
              have h2 : ρ ∈ (Finsupp.embDomain (Function.Embedding.subtype (fun ρ => ρ ∉ A))
                  (Finsupp.subtypeDomain (fun ρ => ρ ∉ A) m.1.1)).support := hmem
              rw [Finsupp.support_embDomain] at h2
              obtain ⟨⟨ρ', hρ'⟩, -, hρeq⟩ := Finset.mem_map.1 h2
              simp only [Function.Embedding.subtype_apply] at hρeq
              rw [← hρeq] at hρ
              exact hρ' hρ
            rw [hz1, (hFmem _).1 m.2 ρ hρ]
          · have h1 := Finsupp.embDomain_apply_self (Function.Embedding.subtype (fun ρ => ρ ∉ A))
              (Finsupp.subtypeDomain (fun ρ => ρ ∉ A) m.1.1) (⟨ρ, hρ⟩ : {ρ // ρ ∉ A})
            rw [Finsupp.subtypeDomain_apply] at h1
            exact h1
        · rfl
      right_inv := by
        intro p
        apply Prod.ext
        · ext ⟨ρ, hρ⟩
          rw [Finsupp.subtypeDomain_apply]
          exact Finsupp.embDomain_apply_self (Function.Embedding.subtype (fun ρ => ρ ∉ A)) p.1 (⟨ρ, hρ⟩ : {ρ // ρ ∉ A})
        · rfl
      map_add' := by
        intro a b
        apply Prod.ext
        · simp [Finsupp.subtypeDomain_add]
        · rfl }
  haveI : Fintype ({ρ // ρ ∉ A}) := Fintype.ofFinite _
  have h0sm : Algebra.Smooth ℂ (MonoidAlgebra ℂ (Multiplicative ({ρ // ρ ∉ A} →₀ ℕ))) :=
    have : Algebra.Smooth ℂ (MvPolynomial ({ρ // ρ ∉ A}) ℂ) := inferInstance
    Algebra.Smooth.of_equiv (A := MvPolynomial ({ρ // ρ ∉ A}) ℂ)
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ({ρ // ρ ∉ A} →₀ ℕ))
  have h1sm : Algebra.Smooth ℂ (MonoidAlgebra ℂ (Multiplicative (Fin l →₀ ℤ))) :=
    TauCeti.SplitTorus.algebraSmooth_coordinateRing ℂ (Fin l)
  have h2sm : Algebra.Smooth ℂ (MonoidAlgebra ℂ (Multiplicative ({ρ // ρ ∉ A} →₀ ℕ)) ⊗[ℂ]
      MonoidAlgebra ℂ (Multiplicative (Fin l →₀ ℤ))) :=
    Algebra.Smooth.comp ℂ (MonoidAlgebra ℂ (Multiplicative ({ρ // ρ ∉ A} →₀ ℕ))) _
  let eTot2 : MonoidAlgebra ℂ (Multiplicative F) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ (({ρ // ρ ∉ A} →₀ ℕ) × (Fin l →₀ ℤ)) :=
    (MonoidAlgebra.domCongr ℂ ℂ eF.toMultiplicative).trans
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ _).symm
  let eTot : MonoidAlgebra ℂ (Multiplicative F) ≃ₐ[ℂ]
      (MonoidAlgebra ℂ (Multiplicative ({ρ // ρ ∉ A} →₀ ℕ)) ⊗[ℂ]
        MonoidAlgebra ℂ (Multiplicative (Fin l →₀ ℤ))) :=
    (MonoidAlgebra.domCongr ℂ ℂ (eF.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _))).trans
      (TauCeti.MonoidAlgebra.prodTensorBialgEquiv ℂ).toAlgEquiv
  have hsmoothT : Algebra.Smooth ℂ (MonoidAlgebra ℂ (Multiplicative F)) :=
    Algebra.Smooth.of_equiv eTot.symm
  have hprime : (positiveMonomialIdeal hi hσ.toIsToricCone A).IsPrime := by
    haveI : NoZeroDivisors (MonoidAlgebra ℂ (Multiplicative F)) :=
      Function.Injective.noZeroDivisors (f := eTot2.toRingHom) eTot2.injective
        (map_zero eTot2.toRingHom) (fun x y => map_mul eTot2.toRingHom x y)
    rw [← hθker]
    exact RingHom.ker_isPrime θ
  exact ⟨hprime, Algebra.Smooth.of_equiv eθ.symm⟩

/-- The zero locus of the positive monomial ideal of a regular cone is irreducible: it is the
closure of its defining prime point. -/
theorem isIrreducible_zeroLocus_positiveMonomialIdeal (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsRegularCone i σ) (A : Finset (ToricRay σ)) :
    IsIrreducible (PrimeSpectrum.zeroLocus
      ((positiveMonomialIdeal hi hσ.toIsToricCone A) : Set (affineCoordinateRing hi σ))) := by
  have hprime := (positiveMonomialIdeal_isPrime_and_smooth hi hσ A).1
  have h1 : PrimeSpectrum.zeroLocus ((positiveMonomialIdeal hi hσ.toIsToricCone A) :
      Set (affineCoordinateRing hi σ)) =
      closure {⟨positiveMonomialIdeal hi hσ.toIsToricCone A, hprime⟩} := by
    rw [PrimeSpectrum.closure_singleton]
  rw [h1]
  exact isIrreducible_iff_closure.2 isIrreducible_singleton

end HodgeAtoms

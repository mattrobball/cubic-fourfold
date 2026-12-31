module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfection
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Some unit of `ℂ` raised to a nonzero integral power is not `1`. -/
@[blueprint "HodgeAtoms.exists_zpow_ne_one_units"]
theorem exists_zpow_ne_one_units (c : ℤ) (hc : c ≠ 0) : ∃ s : ℂˣ, (s ^ c : ℂ) ≠ 1 := by
  refine ⟨Units.mk0 2 (by norm_num), ?_⟩
  intro h
  have h2 : (2 : ℝ) ^ c = 1 := by
    have h' : (((2 : ℝ) ^ c : ℝ) : ℂ) = 1 := by
      push_cast
      exact h
    exact_mod_cast h'
  by_cases hc0 : 0 ≤ c
  · have hpow : (2 : ℝ) ^ c.toNat = 1 := by
      have h3 : (2 : ℝ) ^ c = (2 : ℝ) ^ c.toNat := by
        rw [← zpow_natCast (2 : ℝ) c.toNat, Int.toNat_of_nonneg hc0]
      rwa [h3] at h2
    have htn : c.toNat = 0 := by
      by_contra hn
      have hgt : (1 : ℝ) < 2 ^ c.toNat :=
        one_lt_pow₀ (by norm_num) hn
      linarith
    exact hc (by omega)
  · have hc0' : c < 0 := by omega
    have hpow : (2 : ℝ) ^ (-c).toNat = 1 := by
      have h3 : (2 : ℝ) ^ (-c) = 1 := by
        rw [zpow_neg, inv_eq_one]
        exact h2
      rw [← zpow_natCast (2 : ℝ) (-c).toNat, Int.toNat_of_nonneg (by omega : 0 ≤ -c)]
      exact h3
    have htn : (-c).toNat = 0 := by
      by_contra hn
      have hgt : (1 : ℝ) < 2 ^ (-c).toNat :=
        one_lt_pow₀ (by norm_num) hn
      linarith
    exact hc (by omega)

/-- A complex point of a binary coproduct of schemes over `ℂ` comes from one summand. -/
@[blueprint "HodgeAtoms.complexPoint_coprod_cases"]
theorem complexPoint_coprod_cases {A B : Over S} (q : ComplexPoint (A ⨿ B)) :
    (∃ a : ComplexPoint A, Point.map coprod.inl a = q) ∨
      ∃ b : ComplexPoint B, Point.map coprod.inr b = q := by
  classical
  have hcomp : IsIso (coprodComparison (Over.forget S) A B) := by
    rw [← PreservesColimitPair.iso_hom]; infer_instance
  have hinl : IsOpenImmersion (coprod.inl : A ⟶ A ⨿ B).left := by
    have heq : (coprod.inl : A ⟶ A ⨿ B).left =
        (coprod.inl : A.left ⟶ A.left ⨿ B.left) ≫ coprodComparison (Over.forget S) A B :=
      (inl_coprodComparison (Over.forget S) A B).symm
    rw [heq]
    infer_instance
  have hinr : IsOpenImmersion (coprod.inr : B ⟶ A ⨿ B).left := by
    have heq : (coprod.inr : B ⟶ A ⨿ B).left =
        (coprod.inr : B.left ⟶ A.left ⨿ B.left) ≫ coprodComparison (Over.forget S) A B :=
      (inr_coprodComparison (Over.forget S) A B).symm
    rw [heq]
    infer_instance
  let pt : S := ⟨⊥, inferInstance⟩
  have hpt : ∀ x : S, x = pt := by
    intro x
    apply PrimeSpectrum.ext
    have hx : x.asIdeal = ⊥ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top x.asIdeal with h | h
      · exact h
      · exact absurd h x.isPrime.ne_top
    rw [hx]
  have hinl_left : (coprod.inl : A ⟶ A ⨿ B).left =
      (coprod.inl : A.left ⟶ A.left ⨿ B.left) ≫ coprodComparison (Over.forget S) A B :=
    (inl_coprodComparison (Over.forget S) A B).symm
  have hinr_left : (coprod.inr : B ⟶ A ⨿ B).left =
      (coprod.inr : B.left ⟶ A.left ⨿ B.left) ≫ coprodComparison (Over.forget S) A B :=
    (inr_coprodComparison (Over.forget S) A B).symm
  have hcases :
      (∃ x : A.left, (coprod.inl : A ⟶ A ⨿ B).left x = q.left pt) ∨
        ∃ x : B.left, (coprod.inr : B ⟶ A ⨿ B).left x = q.left pt := by
    obtain ⟨p, hp⟩ := (inferInstance : Surjective
      (coprodComparison (Over.forget S) A B)).surj (q.left pt)
    rw [← hp]
    obtain ⟨q0, rfl⟩ := (AlgebraicGeometry.coprodMk A.left B.left).surjective p
    obtain x | x := q0
    · exact Or.inl ⟨x, by
        rw [hinl_left, Scheme.Hom.comp_apply,
          AlgebraicGeometry.coprodMk_inl]⟩
    · exact Or.inr ⟨x, by
        rw [hinr_left, Scheme.Hom.comp_apply,
          AlgebraicGeometry.coprodMk_inr]⟩
  rcases hcases with ⟨x, hx⟩ | ⟨x, hx⟩
  · have hsub : Set.range ⇑q.left ⊆ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).left := by
      rintro z ⟨w, rfl⟩
      rw [hpt w]
      exact ⟨x, hx⟩
    refine Or.inl ⟨Over.homMk
      (IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ B).left q.left hsub) ?_, ?_⟩
    · have h1 : (IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ B).left q.left hsub) ≫ A.hom =
          (IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ B).left q.left hsub) ≫
            (coprod.inl : A ⟶ A ⨿ B).left ≫ (A ⨿ B).hom := by
        rw [Over.w (coprod.inl : A ⟶ A ⨿ B)]
      rw [h1, ← CategoryTheory.Category.assoc, IsOpenImmersion.lift_fac, Over.w q]
    · ext
      exact IsOpenImmersion.lift_fac _ _ _
  · have hsub : Set.range ⇑q.left ⊆ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).left := by
      rintro z ⟨w, rfl⟩
      rw [hpt w]
      exact ⟨x, hx⟩
    refine Or.inr ⟨Over.homMk
      (IsOpenImmersion.lift (coprod.inr : B ⟶ A ⨿ B).left q.left hsub) ?_, ?_⟩
    · have h1 : (IsOpenImmersion.lift (coprod.inr : B ⟶ A ⨿ B).left q.left hsub) ≫ B.hom =
          (IsOpenImmersion.lift (coprod.inr : B ⟶ A ⨿ B).left q.left hsub) ≫
            (coprod.inr : B ⟶ A ⨿ B).left ≫ (A ⨿ B).hom := by
        rw [Over.w (coprod.inr : B ⟶ A ⨿ B)]
      rw [h1, ← CategoryTheory.Category.assoc, IsOpenImmersion.lift_fac, Over.w q]
    · ext
      exact IsOpenImmersion.lift_fac _ _ _

/-- A point of a Seidel space fixed by a one-parameter subgroup with both exponents and
the combined character nonzero lies in the fibre over `[1,0]` or over `[0,1]`, over a
point fixed by the corresponding power of the action on `Y`. -/
@[blueprint "HodgeAtoms.seidelLoopFixed_classification"]
theorem seidelLoopFixed_classification {k : ℤ} {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] (c₁ c₂ : ℤ) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₁ - k * c₂ ≠ 0)
    (y : SeidelSpace k Y)
    (hy : letI := loopCocharacterAction c₁ c₂ (SeidelSpace k Y)
      ∀ t : ℂˣ, t • y = y) :
    (∃ w : Y, y = seidelFibreZero k Y w ∧ ∀ t : ℂˣ, (t ^ c₁) • w = w) ∨
      ∃ w : Y, y = seidelFibreInfinity k Y w ∧ ∀ t : ℂˣ, (t ^ (c₁ - k * c₂)) • w = w := by
  letI := loopCocharacterAction c₁ c₂ (SeidelSpace k Y)
  obtain ⟨s₀, hs₀⟩ := exists_zpow_ne_one_units c₂ h₂
  obtain ⟨v, w, rfl⟩ : ∃ v w, seidelMk k v w = y := by
    induction y using TauCeti.BalancedProduct.ind with
    | h v w => exact ⟨v, w, rfl⟩
  have heq : seidelMk k (scaleSecondCoordinate (s₀ ^ c₂) v) ((s₀ ^ c₁) • w) =
      seidelMk k v w := by
    have h := hy s₀
    change (loopCocharacter c₁ c₂ s₀) • seidelMk k v w = seidelMk k v w at h
    rw [seidelSpaceAction_mk] at h
    simpa [loopCocharacter] using h
  obtain ⟨u, hu1, -⟩ := (seidelMk_eq_seidelMk_iff (k := k) (Y := Y)).mp heq
  have h0 : (u : ℂ) * v.val 0 = v.val 0 := by
    have h := congrFun (congrArg Subtype.val hu1) 0
    simpa only [scaleSecondCoordinate, seidelVector_smul_val, Matrix.cons_val_zero,
      Matrix.head_cons] using h
  have h1c : (u : ℂ) * v.val 1 = ((s₀ : ℂ) ^ c₂) * v.val 1 := by
    have h := congrFun (congrArg Subtype.val hu1) 1
    rw [seidelVector_smul_val] at h
    have hscale : (scaleSecondCoordinate (s₀ ^ c₂) v).val 1 = ((s₀ : ℂ) ^ c₂) * v.val 1 := by
      simp only [scaleSecondCoordinate, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero, Units.val_zpow_eq_zpow_val]
    rw [hscale] at h
    exact h
  by_cases hv0 : v.val 0 ≠ 0
  · have hu1' : u = 1 := Units.ext (mul_right_cancel₀ hv0 (by simpa using h0))
    have hv1 : v.val 1 = 0 := by
      rw [hu1'] at h1c
      simp only [Units.val_one, one_mul] at h1c
      have hsub : (((s₀ : ℂ) ^ c₂) - 1) * v.val 1 = 0 := by
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr h1c.symm
      rcases mul_eq_zero.mp hsub with h | h
      · exact (hs₀ (eq_of_sub_eq_zero h)).elim
      · exact h
    set t0 : ℂˣ := Units.mk0 (v.val 0) hv0 with ht0
    have hpoint : seidelMk k v w =
        seidelFibreZero k Y (((t0 ^ k)⁻¹) • w) := by
      rw [seidelFibreZero_apply]
      apply (seidelMk_eq_seidelMk_iff (k := k) (Y := Y)).mpr
      refine ⟨t0, ?_, by simp [mul_smul]⟩
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [seidelVector_smul_val, seidelZeroVector_val_zero, seidelZeroVector_val_one, ht0, hv1]
    refine Or.inl ⟨((t0 ^ k)⁻¹) • w, hpoint, fun t => ?_⟩
    have hyt := hy t
    change (loopCocharacter c₁ c₂ t) • seidelMk k v w = seidelMk k v w at hyt
    rw [hpoint, ← seidelFibreZero_equivariant] at hyt
    have hchar : seidelFibreCharacter 0 (loopCocharacter c₁ c₂ t) = t ^ c₁ := by
      have h := DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter c₁ c₂) t
      simpa using h
    rw [hchar] at hyt
    exact seidelFibreZero_injective k Y hyt
  · have hv0' : v.val 0 = 0 := not_not.mp hv0
    have hv1 : v.val 1 ≠ 0 := by
      intro h1z
      exact v.property (funext fun i => by fin_cases i <;> simp [hv0', h1z])
    set t1 : ℂˣ := Units.mk0 (v.val 1) hv1 with ht1
    have hpoint : seidelMk k v w =
        seidelFibreInfinity k Y (((t1 ^ k)⁻¹) • w) := by
      rw [seidelFibreInfinity_apply]
      apply (seidelMk_eq_seidelMk_iff (k := k) (Y := Y)).mpr
      refine ⟨t1, ?_, by simp [mul_smul]⟩
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [seidelVector_smul_val, seidelInfinityVector_val_zero, seidelInfinityVector_val_one, ht1, hv0']
    refine Or.inr ⟨((t1 ^ k)⁻¹) • w, hpoint, fun t => ?_⟩
    have hyt := hy t
    change (loopCocharacter c₁ c₂ t) • seidelMk k v w = seidelMk k v w at hyt
    rw [hpoint, ← seidelFibreInfinity_equivariant] at hyt
    have hchar : seidelFibreCharacter k (loopCocharacter c₁ c₂ t) =
        t ^ (c₁ - k * c₂) := by
      have h := DFunLike.congr_fun (seidelFibreCharacter_comp_loopCocharacter k c₁ c₂) t
      simpa using h
    rw [hchar] at hyt
    exact seidelFibreInfinity_injective k Y hyt

end HodgeAtoms

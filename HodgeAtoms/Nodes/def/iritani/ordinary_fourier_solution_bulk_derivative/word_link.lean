module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {L J I D : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

/-- The grade of a series: all elements with nonzero coefficient have this grade. -/
def BulkGrade {θ : J → ℤ} {A : AddSubmonoid (L × (J →₀ ℕ))}
    {hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite}
    {c : J →₀ ℕ} (n : ℕ) (f : TwistSeries (bulkTwist θ A hA c)) : Prop :=
  ∀ s, f.coeff s ≠ 0 → s.1.2 = n

theorem bulkGrade_iff {θ : J → ℤ} {A : AddSubmonoid (L × (J →₀ ℕ))}
    {hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite}
    {c : J →₀ ℕ} (n : ℕ) (f : TwistSeries (bulkTwist θ A hA c)) :
    BulkGrade n f ↔ ∀ s, f.coeff s ≠ 0 → s.1.2 = n := by
  rfl

theorem BulkGrade.mul {c : J →₀ ℕ} {n n' : ℕ} {f g : TwistSeries (bulkTwist θ A hA c)}
    (hf : BulkGrade n f) (hg : BulkGrade n' g) : BulkGrade (n + n') (f * g) := by
  intro s hs
  obtain ⟨p, hp, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ s hs
  obtain ⟨-, -, h3⟩ := ((bulkTwist θ A hA c).mem_anti _ _).mp hp
  have h4 : p.1.1.2 + p.2.1.2 = s.1.2 := congrArg (fun q => q.1.2) h3
  rw [← h4, hf _ h1, hg _ h2]

theorem BulkGrade.lift (c : J →₀ ℕ) (n : ℕ) (F : L × (J →₀ ℕ) → ℂ) :
    BulkGrade n (bulkLift θ A hA c n F) := by
  intro s hs
  rw [bulkLift_coeff] at hs
  by_contra h
  exact hs (if_neg fun h' => h h'.1)

theorem BulkGrade.word (c : J →₀ ℕ) (x : I → L × (J →₀ ℕ) → ℂ) (w : List I) :
    BulkGrade 0 (w.map fun i => bulkLift θ A hA c 0 (x i)).prod := by
  induction w with
  | nil =>
    intro s hs
    rw [List.map_nil, List.prod_nil, TwistSeries.coeff_one] at hs
    have h0 : s = 0 := by
      by_contra h0
      exact hs (if_neg h0)
    rw [h0]
    rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons]
    exact (BulkGrade.lift θ A hA c 0 (x i)).mul θ A hA ih

theorem BulkGrade.classMonomial [Zero D] (c : J →₀ ℕ) (e : D → L) (χ : D → ℂ)
    (x : I → L × (J →₀ ℕ) → ℂ) (p : D × (I →₀ ℕ)) :
    BulkGrade 0 (bulkClassMonomial θ A hA c e χ x p) := by
  rw [bulkClassMonomial_def, superMonomial_def]
  refine BulkGrade.mul θ A hA (n := 0) (n' := 0) (fun s hs => ?_) (BulkGrade.word θ A hA c x _)
  rw [bulkClass_coeff_ne_zero θ A hA c e χ p.1 s hs]

/-- A series of grade `n` is the lift of its coefficients. -/
theorem bulkLift_coeff_grade (c : J →₀ ℕ) (n : ℕ) (f : TwistSeries (bulkTwist θ A hA c))
    (hf : BulkGrade n f) :
    bulkLift θ A hA c n (fun x => f.coeff ((x.1, n), x.2)) = f := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  obtain ⟨⟨l, n'⟩, m⟩ := s
  rw [bulkLift_coeff]
  by_cases h : n' = n
  · subst h
    exact if_pos ⟨rfl, hK, hg⟩
  · rw [if_neg fun h' => h h'.1]
    by_contra h0
    exact h (hf _ (Ne.symm h0))

/-- The coefficient of a lifted family times a class series. -/
theorem bulkClass_lift_coeff [Zero D] (c : J →₀ ℕ) (e : D → L) (χ : D → ℂ)
    (he : ∀ d, (e d, 0) ∈ A) (n : ℕ) (F : L × (J →₀ ℕ) → ℂ)
    (hF : ∀ x, (x.1, x.2 + n • c) ∉ A → F x = 0) (d : D) (l : L) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    (bulkClass θ A hA c e χ d * bulkLift θ A hA c n F).coeff ((l, n), m) =
      χ d * F (l - e d, m) := by
  by_cases hK : (l, m + n • c) ∈ A
  · rw [bulkClass_mul_coeff θ A hA c e χ he d _ l n m
      ⟨(bulkTwist_mem_K θ A hA c _).mpr hK, (bulkTwist_good θ A hA c _).mpr hm⟩, bulkLift_coeff_eq θ A hA c n F hF _ m hm]
  · rw [TwistSeries.coeff_eq_zero _ _ fun h => hK ((bulkTwist_mem_K θ A hA c _).mp h.1), hF _ fun h => hK ?_, mul_zero]
    have h1 := A.add_mem (he d) h
    have h2 : ((e d, 0) : L × (J →₀ ℕ)) + (l - e d, m + n • c) = (l, m + n • c) :=
      Prod.ext (add_sub_cancel (e d) l) (zero_add _)
    rwa [h2] at h1

variable (a : J)

/-- The left derivative of a family supported in `A` is supported in the shift of `A`. -/
theorem bulkFamilyDeriv_support (F : L × (J →₀ ℕ) → ℂ) (hF : ∀ x, x ∉ A → F x = 0)
    (x : L × (J →₀ ℕ)) (hx : (x.1, x.2 + 1 • Finsupp.single a 1) ∉ A) :
    bulkFamilyDeriv θ a F x = 0 := by
  rw [one_smul] at hx
  rw [bulkFamilyDeriv_def, hF _ hx, mul_zero]

/-- The twisted product is the product with the twisted first factor. -/
theorem bulkFamilyProdTw_eq (F G : L × (J →₀ ℕ) → ℂ) :
    bulkFamilyProdTw θ a F G =
      bulkFamilyProd θ (fun x => (bulkDerivSign θ a x.2 : ℂ) * F x) G := by
  funext s
  rw [bulkFamilyProdTw_def, bulkFamilyProd_def]
  refine finsum_congr fun p => ?_
  by_cases h : p.1 + p.2 = s
  · rw [if_pos h, if_pos h]
    ring
  · rw [if_neg h, if_neg h]

/-- On a family of fixed parity the sign of the derivative is constant. -/
theorem bulkLift_twist (c : J →₀ ℕ) (n : ℕ) (F : L × (J →₀ ℕ) → ℂ) (q : ℤ)
    (hF : ∀ x, F x ≠ 0 → (Odd (bulkOddExp θ x.2) ↔ Odd q)) :
    bulkLift θ A hA c n (fun x => (bulkDerivSign θ a x.2 : ℂ) * F x) =
      (if Odd (θ a) ∧ Odd q then (-1 : ℂ) else 1) • bulkLift θ A hA c n F := by
  rw [← bulkLift_smul]
  congr 1
  funext x
  by_cases h0 : F x = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 1
    rw [bulkDerivSign_def]
    have h1 : Odd (x.2.sum fun j n => (n : ℤ) * θ j) ↔ Odd q :=
      (bulkOddExp_parity θ x.2).trans (hF x h0)
    by_cases h2 : Odd (θ a) ∧ Odd q
    · rw [if_pos h2, if_pos ⟨h2.1, h1.mpr h2.2⟩, Int.cast_neg, Int.cast_one]
    · rw [if_neg h2, if_neg fun h => h2 ⟨h.1, h1.mp h.2⟩, Int.cast_one]

/-- The derivative of a product of families is supported in the shift of `A`. -/
theorem bulkFamilyProdListDeriv_support (Fs : List (L × (J →₀ ℕ) → ℂ))
    (hFs : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0) (x : L × (J →₀ ℕ))
    (hx : (x.1, x.2 + 1 • Finsupp.single a 1) ∉ A) :
    bulkFamilyProdListDeriv θ a Fs x = 0 := by
  induction Fs generalizing x with
  | nil => rw [bulkFamilyProdListDeriv_nil]
  | cons F Fs ih =>
    have hF := hFs F List.mem_cons_self
    have hFs' : ∀ F' ∈ Fs, ∀ x, x ∉ A → F' x = 0 := fun F' h =>
      hFs F' (List.mem_cons_of_mem _ h)
    have hz : ∀ (G : L × (J →₀ ℕ) → ℂ), (∀ x, x ∉ A → G x = 0) →
        ∀ x : L × (J →₀ ℕ), (x.1, x.2 + 0 • Finsupp.single a 1) ∉ A → G x = 0 := by
      intro G hG x hx
      rw [zero_smul, add_zero] at hx
      exact hG x hx
    have h1 := bulkFamilyProd_support θ A (Finsupp.single a 1) 1 0 _ _
      (bulkFamilyDeriv_support θ A a F hF) (hz _ (bulkFamilyProdList_support θ A Fs hFs')) x hx
    have h2 := bulkFamilyProd_support θ A (Finsupp.single a 1) 0 1
      (fun x => (bulkDerivSign θ a x.2 : ℂ) * F x) _
      (hz _ fun x hx => by rw [hF x hx, mul_zero]) (fun x hx => ih hFs' x hx) x hx
    rw [bulkFamilyProdListDeriv_cons]
    show bulkFamilyProd θ _ _ x + bulkFamilyProdTw θ a F _ x = 0
    rw [h1, bulkFamilyProdTw_eq, h2, add_zero]

/-- The lift of the derivative of a product with one more factor. -/
theorem bulkLift_prodListDeriv_cons (F : L × (J →₀ ℕ) → ℂ) (Fs : List (L × (J →₀ ℕ) → ℂ))
    (hF : ∀ x, x ∉ A → F x = 0) (hFs : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0) :
    bulkLift θ A hA (Finsupp.single a 1) 1 (bulkFamilyProdListDeriv θ a (F :: Fs)) =
      bulkLift θ A hA (Finsupp.single a 1) 1 (bulkFamilyDeriv θ a F) *
          (Fs.map (bulkLift θ A hA (Finsupp.single a 1) 0)).prod +
        bulkLift θ A hA (Finsupp.single a 1) 0 (fun x => (bulkDerivSign θ a x.2 : ℂ) * F x) *
          bulkLift θ A hA (Finsupp.single a 1) 1 (bulkFamilyProdListDeriv θ a Fs) := by
  have hz : ∀ (G : L × (J →₀ ℕ) → ℂ), (∀ x, x ∉ A → G x = 0) →
      ∀ x : L × (J →₀ ℕ), (x.1, x.2 + 0 • Finsupp.single a 1) ∉ A → G x = 0 := by
    intro G hG x hx
    rw [zero_smul, add_zero] at hx
    exact hG x hx
  rw [bulkLift_prodList θ A hA _ Fs hFs,
    bulkLift_mul θ A hA _ 1 0 _ _ (bulkFamilyDeriv_support θ A a F hF)
      (hz _ (bulkFamilyProdList_support θ A Fs hFs)),
    bulkLift_mul θ A hA _ 0 1 _ _
      (hz _ fun x hx => by rw [hF x hx, mul_zero])
      (bulkFamilyProdListDeriv_support θ A a Fs hFs), ← bulkFamilyProdTw_eq,
    bulkFamilyProdListDeriv_cons]
  exact bulkLift_add θ A hA _ 1 _ _

/-- The lift of the derivative of a word of families of fixed parities is the signed derivative of
the word in the ring of series. -/
theorem bulkLift_word_deriv (ϑ : I → ℤ) (x : I → L × (J →₀ ℕ) → ℂ)
    (hx : ∀ i s, s ∉ A → x i s = 0)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i))) (w : List I) :
    bulkLift θ A hA (Finsupp.single a 1) 1 (bulkFamilyProdListDeriv θ a (w.map x)) =
      superWordDeriv ϑ (fun i => bulkLift θ A hA (Finsupp.single a 1) 0 (x i)) (θ a)
        (fun i => bulkLift θ A hA (Finsupp.single a 1) 1 (bulkFamilyDeriv θ a (x i))) w := by
  induction w with
  | nil =>
    rw [List.map_nil, bulkFamilyProdListDeriv_nil, bulkLift_zero, superWordDeriv_nil]
  | cons i w ih =>
    have hw : ∀ F ∈ w.map x, ∀ s, s ∉ A → F s = 0 := by
      intro F hF s hs
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hF
      exact hx j s hs
    rw [List.map_cons, bulkLift_prodListDeriv_cons θ A hA a _ _ (hx i) hw, ih,
      bulkLift_twist θ A hA a _ 0 _ (ϑ i) (hpar i), List.map_map, superWordDeriv_cons]
    rfl

end

end HodgeAtoms

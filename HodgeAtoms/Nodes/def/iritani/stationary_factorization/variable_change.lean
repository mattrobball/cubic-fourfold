module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_kernel
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Hom.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Algebra.BigOperators.Finsupp.Basic

public noncomputable section

open scoped Classical

namespace HodgeAtoms

variable {J J' : Type*} [LinearOrder J] [LinearOrder J']

/-- The exponents of the variables in the image of an embedding of the sets of variables. -/
def restrictBulk (ι : J ↪o J') : (J' →₀ ℕ) →+ (J →₀ ℕ) :=
  Finsupp.comapDomain.addMonoidHom ι.injective

theorem restrictBulk_apply (ι : J ↪o J') (m : J' →₀ ℕ) (j : J) :
    restrictBulk ι m j = m (ι j) := by
  rfl

theorem restrictBulk_embDomain (ι : J ↪o J') (m : J →₀ ℕ) :
    restrictBulk ι (m.embDomain ι.toEmbedding) = m := by
  refine Finsupp.ext fun j => ?_
  rw [restrictBulk_apply]
  exact Finsupp.embDomain_apply_self ι.toEmbedding m j

theorem restrictBulk_single (ι : J ↪o J') (j : J) (n : ℕ) :
    restrictBulk ι (Finsupp.single (ι j) n) = Finsupp.single j n := by
  refine Finsupp.ext fun i => ?_
  rw [restrictBulk_apply]
  by_cases h : i = j
  · subst h
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne fun h' => h (ι.injective h')]

theorem restrictBulk_single_of_notMem (ι : J ↪o J') (a : J') (ha : a ∉ Set.range ι) (n : ℕ) :
    restrictBulk ι (Finsupp.single a n) = 0 := by
  refine Finsupp.ext fun i => ?_
  rw [restrictBulk_apply, Finsupp.single_eq_of_ne fun h => ha ⟨i, h⟩, Finsupp.zero_apply]

/-- A sum over the variables, with terms zero outside of the image, is a sum over the image. -/
theorem sum_restrictBulk {M : Type*} [AddCommMonoid M] (ι : J ↪o J') (m : J' →₀ ℕ)
    (f : J' → ℕ → M) (hf : ∀ a, a ∉ Set.range ι → ∀ n, f a n = 0) :
    (restrictBulk ι m).sum (fun j n => f (ι j) n) = m.sum f := by
  have h := Finset.sum_preimage ι m.support ι.injective.injOn (fun a => f a (m a))
    fun a _ ha => hf a ha _
  exact h

theorem bulkCrossExp_restrict (ι : J ↪o J') (θ : J → ℤ) (θ' : J' → ℤ) (hθ : ∀ j, θ' (ι j) = θ j)
    (heven : ∀ a, a ∉ Set.range ι → ¬ Odd (θ' a)) (m₁ m₂ : J' →₀ ℕ) :
    bulkCrossExp θ' m₁ m₂ = bulkCrossExp θ (restrictBulk ι m₁) (restrictBulk ι m₂) := by
  rw [bulkCrossExp_def, bulkCrossExp_def]
  rw [← sum_restrictBulk ι m₁]
  · refine Finsupp.sum_congr fun j _ => ?_
    congr 1
    rw [← sum_restrictBulk ι m₂]
    · refine Finsupp.sum_congr fun k _ => ?_
      by_cases h : Odd (θ j) ∧ Odd (θ k) ∧ k < j
      · rw [ite_eq_left h, ite_eq_left ⟨(hθ j).symm ▸ h.1, (hθ k).symm ▸ h.2.1,
          ι.lt_iff_lt.mpr h.2.2⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨hθ j ▸ h'.1, hθ k ▸ h'.2.1,
          ι.lt_iff_lt.mp h'.2.2⟩]
    · exact fun a ha n => ite_eq_right fun h => heven a ha h.2.1
  · intro a ha n
    have hz : m₂.sum (fun k nk => if Odd (θ' a) ∧ Odd (θ' k) ∧ k < a then nk else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => ite_eq_right fun h => heven a ha h.1
    rw [hz, mul_zero]

theorem good_restrict_iff (ι : J ↪o J') (θ : J → ℤ) (θ' : J' → ℤ) (hθ : ∀ j, θ' (ι j) = θ j)
    (heven : ∀ a, a ∉ Set.range ι → ¬ Odd (θ' a)) (m : J' →₀ ℕ) :
    (∀ j, Odd (θ j) → restrictBulk ι m j ≤ 1) ↔ ∀ a, Odd (θ' a) → m a ≤ 1 := by
  constructor
  · intro h a ha
    obtain ⟨j, rfl⟩ : a ∈ Set.range ι := by
      by_contra h'
      exact heven a h' ha
    exact h j (hθ j ▸ ha)
  · intro h j hj
    exact h (ι j) ((hθ j).symm ▸ hj)

variable {L L' : Type*} [AddCommGroup L] [AddCommGroup L']
    {A : AddSubmonoid (L × (J →₀ ℕ))} {A' : AddSubmonoid (L' × (J' →₀ ℕ))}
    {hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite}
    {hA' : ∀ x ∈ A', {fs : List (L' × (J' →₀ ℕ)) | (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧
      fs.sum = x}.Finite}

/-- The inclusion of the series in some of the variables into the series in all of them, where the
other variables are even; the exponents of `L` are changed along `f` with the character `χ`. -/
def extendKernel (ι : J ↪o J') (θ : J → ℤ) (θ' : J' → ℤ) (hθ : ∀ j, θ' (ι j) = θ j)
    (heven : ∀ a, a ∉ Set.range ι → ¬ Odd (θ' a)) (f : L →+ L') (hf : Function.Injective f)
    (χ : L → ℂ) (h0 : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (hK : ∀ l m, (l, m) ∈ A → (f l, m.embDomain ι.toEmbedding) ∈ A') :
    TwistKernel (familyTwist θ A hA) (familyTwist θ' A' hA') :=
  TwistKernel.monomial _ _
    (f.prodMap (Finsupp.mapDomain.addMonoidHom ι))
    (fun p => χ p.1) h0 (fun a b => hχ a.1 b.1)
    (fun p hp _ => by
      have h1 := hK p.1 p.2 ((familyTwist_mem_K θ A hA p).mp hp)
      rw [Finsupp.embDomain_eq_mapDomain] at h1
      exact (familyTwist_mem_K θ' A' hA' _).mpr h1)
    (fun p _ _ => by
      rw [familyTwist_good, familyTwist_good, ← good_restrict_iff ι θ θ' hθ heven]
      show (∀ j, Odd (θ j) → restrictBulk ι (Finsupp.mapDomain ι p.2) j ≤ 1) ↔ _
      rw [show Finsupp.mapDomain ι p.2 = p.2.embDomain ι.toEmbedding from
        (Finsupp.embDomain_eq_mapDomain _ _).symm, restrictBulk_embDomain])
    (fun p q _ _ => by
      rw [familyTwist_sgn, familyTwist_sgn, bulkCrossExp_restrict ι θ θ' hθ heven]
      show (-1 : ℂ) ^ bulkCrossExp θ (restrictBulk ι (Finsupp.mapDomain ι p.2))
        (restrictBulk ι (Finsupp.mapDomain ι q.2)) = _
      rw [show Finsupp.mapDomain ι p.2 = p.2.embDomain ι.toEmbedding from
        (Finsupp.embDomain_eq_mapDomain _ _).symm,
        show Finsupp.mapDomain ι q.2 = q.2.embDomain ι.toEmbedding from
        (Finsupp.embDomain_eq_mapDomain _ _).symm, restrictBulk_embDomain, restrictBulk_embDomain])
    (fun q => if h : ∃ l, f l = q.1 then {(h.choose, restrictBulk ι q.2)} else ∅)
    (fun p _ _ => by
      have h : ∃ l, f l = f p.1 := ⟨p.1, rfl⟩
      show p ∈ (if h : ∃ l, f l = f p.1 then
        ({(h.choose, restrictBulk ι (Finsupp.mapDomain ι p.2))} : Finset _) else ∅)
      rw [dite_eq_left h, Finset.mem_singleton, show Finsupp.mapDomain ι p.2 =
        p.2.embDomain ι.toEmbedding from (Finsupp.embDomain_eq_mapDomain _ _).symm,
        restrictBulk_embDomain]
      exact Prod.ext (hf h.choose_spec).symm rfl)

theorem extendKernel_ker (ι : J ↪o J') (θ : J → ℤ) (θ' : J' → ℤ) (hθ : ∀ j, θ' (ι j) = θ j)
    (heven : ∀ a, a ∉ Set.range ι → ¬ Odd (θ' a)) (f : L →+ L') (hf : Function.Injective f)
    (χ : L → ℂ) (h0 : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (hK : ∀ l m, (l, m) ∈ A → (f l, m.embDomain ι.toEmbedding) ∈ A') (p : L × (J →₀ ℕ))
    (q : L' × (J' →₀ ℕ)) :
    (extendKernel (hA := hA) (hA' := hA') ι θ θ' hθ heven f hf χ h0 hχ hK).ker p q =
      if (f p.1, p.2.embDomain ι.toEmbedding) = q then χ p.1 else 0 := by
  have h : (f p.1, p.2.embDomain ι.toEmbedding) =
      (f.prodMap (Finsupp.mapDomain.addMonoidHom ι)) p :=
    Prod.ext rfl (Finsupp.embDomain_eq_mapDomain _ _)
  rw [extendKernel, TwistKernel.monomial_ker, h]
  by_cases hq : (f.prodMap (Finsupp.mapDomain.addMonoidHom ι)) p = q
  · rw [ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- The substitution which sends the variable `s` to zero and the variable `ε` to a constant times
the monomial with exponent `e₀` of `L`, and keeps the other variables. -/
def specializeKernel (ι : J ↪o J') (θ : J → ℤ) (θ' : J' → ℤ) (hθ : ∀ j, θ' (ι j) = θ j)
    (heven : ∀ a, a ∉ Set.range ι → ¬ Odd (θ' a)) (s ε : J')
    (hrange : ∀ a, a ∉ Set.range ι → a = s ∨ a = ε) (hει : ε ∉ Set.range ι) (e₀ : L) (a₀ : ℂ)
    (A' : AddSubmonoid (L × (J' →₀ ℕ)))
    (hA' : ∀ x ∈ A', {fs : List (L × (J' →₀ ℕ)) | (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧
      fs.sum = x}.Finite)
    (hK : ∀ l m, (l, m) ∈ A' → m s = 0 → (l + m ε • e₀, restrictBulk ι m) ∈ A)
    (bd : L × (J →₀ ℕ) → ℕ)
    (hbd : ∀ l m, (l, m) ∈ A' → m s = 0 → m ε ≤ bd (l + m ε • e₀, restrictBulk ι m)) :
    TwistKernel (familyTwist θ' A' hA') (familyTwist θ A hA) :=
  TwistKernel.monomial _ _
    (((AddMonoidHom.fst L (J' →₀ ℕ)) + ((multiplesHom L e₀).comp
        ((Finsupp.applyAddHom ε).comp (AddMonoidHom.snd L (J' →₀ ℕ))))).prod
      ((restrictBulk ι).comp (AddMonoidHom.snd L (J' →₀ ℕ))))
    (fun p => (0 : ℂ) ^ p.2 s * a₀ ^ p.2 ε)
    (by
      show (0 : ℂ) ^ 0 * a₀ ^ 0 = 1
      rw [pow_zero, pow_zero, one_mul])
    (fun a b => by
      show (0 : ℂ) ^ (a.2 s + b.2 s) * a₀ ^ (a.2 ε + b.2 ε) = _
      rw [pow_add, pow_add, mul_mul_mul_comm])
    (fun p hp hne => (familyTwist_mem_K θ A hA _).mpr (hK p.1 p.2 ((familyTwist_mem_K θ' A' hA' p).mp hp) (by
      by_contra h
      exact hne (by rw [zero_pow h, zero_mul]))))
    (fun p _ _ => by
      rw [familyTwist_good, familyTwist_good]
      exact good_restrict_iff ι θ θ' hθ heven p.2)
    (fun p q _ _ => by
      rw [familyTwist_sgn, familyTwist_sgn, bulkCrossExp_restrict ι θ θ' hθ heven]
      rfl)
    (fun q => (Finset.range (bd q + 1)).image fun n =>
      (q.1 - n • e₀, q.2.embDomain ι.toEmbedding + Finsupp.single ε n))
    (fun p hp hne => by
      have hs : p.2 s = 0 := by
        by_contra h
        exact hne (by rw [zero_pow h, zero_mul])
      refine Finset.mem_image.mpr ⟨p.2 ε, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hbd p.1 p.2 ((familyTwist_mem_K θ' A' hA' p).mp hp) hs)), Prod.ext (add_sub_cancel_right _ _) ?_⟩
      show (restrictBulk ι p.2).embDomain ι.toEmbedding + Finsupp.single ε (p.2 ε) = p.2
      refine Finsupp.ext fun a => ?_
      rw [Finsupp.add_apply]
      by_cases ha : a ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := ha
        rw [Finsupp.single_eq_of_ne fun h => hει ⟨j, h⟩, add_zero]
        exact (Finsupp.embDomain_apply_self ι.toEmbedding _ j).trans (restrictBulk_apply ι p.2 j)
      · rw [Finsupp.embDomain_notin_range _ _ _ ha, zero_add]
        by_cases haε : a = ε
        · rw [haε, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne haε, (hrange a ha).resolve_right haε, hs])

theorem specializeKernel_ker (ι : J ↪o J') (θ : J → ℤ) (θ' : J' → ℤ) (hθ : ∀ j, θ' (ι j) = θ j)
    (heven : ∀ a, a ∉ Set.range ι → ¬ Odd (θ' a)) (s ε : J')
    (hrange : ∀ a, a ∉ Set.range ι → a = s ∨ a = ε) (hει : ε ∉ Set.range ι) (e₀ : L) (a₀ : ℂ)
    (A' : AddSubmonoid (L × (J' →₀ ℕ)))
    (hA' : ∀ x ∈ A', {fs : List (L × (J' →₀ ℕ)) | (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧
      fs.sum = x}.Finite)
    (hK : ∀ l m, (l, m) ∈ A' → m s = 0 → (l + m ε • e₀, restrictBulk ι m) ∈ A)
    (bd : L × (J →₀ ℕ) → ℕ)
    (hbd : ∀ l m, (l, m) ∈ A' → m s = 0 → m ε ≤ bd (l + m ε • e₀, restrictBulk ι m))
    (p : L × (J' →₀ ℕ)) (q : L × (J →₀ ℕ)) :
    (specializeKernel (hA := hA) ι θ θ' hθ heven s ε hrange hει e₀ a₀ A' hA' hK bd hbd).ker p q =
      if (p.1 + p.2 ε • e₀, restrictBulk ι p.2) = q then (0 : ℂ) ^ p.2 s * a₀ ^ p.2 ε else 0 := by
  rw [specializeKernel, TwistKernel.monomial_ker]
  congr 1

end HodgeAtoms

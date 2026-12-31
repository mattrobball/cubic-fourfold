module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public section

open TauCeti

namespace HodgeAtoms

/-- Let `φ` be a linear map from a filtered module `M` to a filtered module `X` which is separated
and complete. If `φ` respects the filtrations, has dense image, and an element is in level `k` as
soon as its image is, then `φ` extends to an isomorphism from the limit of the quotients of `M` to
`X`. The value of the extension at `t` is, modulo level `n`, the value of `φ` at any element of `M`
which represents `t` modulo level `n`. -/
@[blueprint "quotient_tower_lim_equiv"]
theorem quotientTower_exists_lim_equiv {R M X : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] (K : ℕ → Submodule R M) (hK : Antitone K)
    (E : ℕ → Submodule R X) (hE : Antitone E) (φ : M →ₗ[R] X)
    (hsep : ∀ x, (∀ k, x ∈ E k) → x = 0)
    (hcomplete : ∀ x : ℕ → X, (∀ n, x (n + 1) - x n ∈ E n) → ∃ y, ∀ n, y - x n ∈ E n)
    (hmap : ∀ k, ∀ v ∈ K k, φ v ∈ E k) (hdense : ∀ x k, ∃ v, x - φ v ∈ E k)
    (hreflect : ∀ k v, φ v ∈ E k → v ∈ K k) :
    ∃ Φ : (ModuleTower.quotients K hK).lim ≃ₗ[R] X,
      (∀ v, Φ (ModuleTower.toLimQuotients K hK v) = φ v) ∧
      ∀ t n v, ModuleTower.quotientsπ K hK n v = (ModuleTower.quotients K hK).limπ n t →
        Φ t - φ v ∈ E n := by
  have hrep : ∀ (t : (ModuleTower.quotients K hK).lim) (n : ℕ), ∃ v,
      ModuleTower.quotientsπ K hK n v = (ModuleTower.quotients K hK).limπ n t :=
    fun t n => ModuleTower.quotientsπ_surjective K hK n _
  have hdiff : ∀ {t : (ModuleTower.quotients K hK).lim} {n : ℕ} {v w : M},
      ModuleTower.quotientsπ K hK n v = (ModuleTower.quotients K hK).limπ n t →
      ModuleTower.quotientsπ K hK n w = (ModuleTower.quotients K hK).limπ n t →
      v - w ∈ K n :=
    fun hv hw => (ModuleTower.quotientsπ_eq_quotientsπ_iff K hK).mp (hv.trans hw.symm)
  have hmap_sub : ∀ {n : ℕ} {a b : M}, a - b ∈ K n → φ a - φ b ∈ E n := by
    intro n a b hab
    have h := hmap n _ hab
    rwa [map_sub] at h
  have hex : ∀ t : (ModuleTower.quotients K hK).lim, ∃ y, ∀ n v,
      ModuleTower.quotientsπ K hK n v = (ModuleTower.quotients K hK).limπ n t →
      y - φ v ∈ E n := by
    intro t
    choose v hv using fun n => hrep t n
    have hstep : ∀ n, φ (v (n + 1)) - φ (v n) ∈ E n := by
      intro n
      apply hmap_sub
      apply hdiff _ (hv n)
      exact ModuleTower.quotientsπ_eq_limπ_of_le (Nat.le_succ n) (hv (n + 1))
    obtain ⟨y, hy⟩ := hcomplete (fun n => φ (v n)) hstep
    refine ⟨y, fun n w hw => ?_⟩
    have h2 : φ w - φ (v n) ∈ E n := hmap_sub (hdiff hw (hv n))
    have heq : y - φ w = (y - φ (v n)) - (φ w - φ (v n)) := by abel
    rw [heq]
    exact sub_mem (hy n) h2
  choose Φ hΦ using hex
  have huniq : ∀ {t : (ModuleTower.quotients K hK).lim} {y₁ y₂ : X},
      (∀ n v, ModuleTower.quotientsπ K hK n v = (ModuleTower.quotients K hK).limπ n t →
        y₁ - φ v ∈ E n) →
      (∀ n v, ModuleTower.quotientsπ K hK n v = (ModuleTower.quotients K hK).limπ n t →
        y₂ - φ v ∈ E n) → y₁ = y₂ := by
    intro t y₁ y₂ h₁ h₂
    have hmem : ∀ n, y₁ - y₂ ∈ E n := by
      intro n
      obtain ⟨v, hv⟩ := hrep t n
      have heq : y₁ - y₂ = (y₁ - φ v) - (y₂ - φ v) := by abel
      rw [heq]
      exact sub_mem (h₁ n v hv) (h₂ n v hv)
    exact sub_eq_zero.mp (hsep _ hmem)
  have hadd : ∀ s t : (ModuleTower.quotients K hK).lim, Φ (s + t) = Φ s + Φ t := by
    intro s t
    apply huniq (hΦ _)
    intro n v hv
    obtain ⟨v₁, hv₁⟩ := hrep s n
    obtain ⟨v₂, hv₂⟩ := hrep t n
    have hv₁₂ : ModuleTower.quotientsπ K hK n (v₁ + v₂) =
        (ModuleTower.quotients K hK).limπ n (s + t) := by
      simp [map_add, hv₁, hv₂]
    have h₂ : φ v - φ (v₁ + v₂) ∈ E n := hmap_sub (hdiff hv hv₁₂)
    have h₃ : (Φ s + Φ t) - φ (v₁ + v₂) ∈ E n := by
      have heq : (Φ s + Φ t) - φ (v₁ + v₂) = (Φ s - φ v₁) + (Φ t - φ v₂) := by
        rw [map_add]; abel
      rw [heq]
      exact add_mem (hΦ s n v₁ hv₁) (hΦ t n v₂ hv₂)
    have heq : (Φ s + Φ t) - φ v = ((Φ s + Φ t) - φ (v₁ + v₂)) - (φ v - φ (v₁ + v₂)) := by
      abel
    rw [heq]
    exact sub_mem h₃ h₂
  have hsmul : ∀ (c : R) (t : (ModuleTower.quotients K hK).lim), Φ (c • t) = c • Φ t := by
    intro c t
    apply huniq (hΦ _)
    intro n v hv
    obtain ⟨v₀, hv₀⟩ := hrep t n
    have hv₀' : ModuleTower.quotientsπ K hK n (c • v₀) =
        (ModuleTower.quotients K hK).limπ n (c • t) := by
      simp [map_smul, hv₀]
    have h₂ : φ v - φ (c • v₀) ∈ E n := hmap_sub (hdiff hv hv₀')
    have h₃ : c • Φ t - φ (c • v₀) ∈ E n := by
      have heq : c • Φ t - φ (c • v₀) = c • (Φ t - φ v₀) := by
        rw [map_smul, smul_sub]
      rw [heq]
      exact (E n).smul_mem c (hΦ t n v₀ hv₀)
    have heq : c • Φ t - φ v = (c • Φ t - φ (c • v₀)) - (φ v - φ (c • v₀)) := by abel
    rw [heq]
    exact sub_mem h₃ h₂
  let Φlin : (ModuleTower.quotients K hK).lim →ₗ[R] X :=
    { toFun := Φ, map_add' := hadd, map_smul' := hsmul }
  have hinj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have ht' : Φ t = 0 := ht
    apply (ModuleTower.quotients K hK).lim_ext
    intro n
    obtain ⟨v, hv⟩ := hrep t n
    have h₁ : Φ t - φ v ∈ E n := hΦ t n v hv
    rw [ht'] at h₁
    have h₂ : φ v ∈ E n := by
      have hneg : -(φ v) ∈ E n := by simpa using h₁
      exact (E n).neg_mem_iff.mp hneg
    have h₃ : v ∈ K n := hreflect n v h₂
    have h₄ : ModuleTower.quotientsπ K hK n v = 0 :=
      (ModuleTower.quotientsπ_eq_zero_iff K hK).mpr h₃
    rw [map_zero, ← hv, h₄]
  have hsurj : Function.Surjective Φlin := by
    intro x
    choose v hv using fun n => hdense x n
    have hcompat : ∀ n, ModuleTower.quotientsπ K hK n (v (n + 1)) =
        ModuleTower.quotientsπ K hK n (v n) := by
      intro n
      apply (ModuleTower.quotientsπ_eq_quotientsπ_iff K hK).mpr
      apply hreflect
      rw [map_sub]
      have h₂ : x - φ (v (n + 1)) ∈ E n := hE (Nat.le_succ n) (hv (n + 1))
      have heq : φ (v (n + 1)) - φ (v n) = (x - φ (v n)) - (x - φ (v (n + 1))) := by abel
      rw [heq]
      exact sub_mem (hv n) h₂
    let t : (ModuleTower.quotients K hK).lim :=
      ⟨fun n => ModuleTower.quotientsπ K hK n (v n),
        (ModuleTower.quotients K hK).mem_lim.mpr fun n => by
          rw [ModuleTower.transition_quotientsπ]
          exact hcompat n⟩
    have htπ : ∀ n, (ModuleTower.quotients K hK).limπ n t =
        ModuleTower.quotientsπ K hK n (v n) :=
      fun n => (ModuleTower.quotients K hK).limπ_apply n t
    refine ⟨t, ?_⟩
    show Φ t = x
    apply huniq (hΦ t)
    intro n w hw
    have hw' : ModuleTower.quotientsπ K hK n w = ModuleTower.quotientsπ K hK n (v n) :=
      hw.trans (htπ n)
    have h₂ : φ w - φ (v n) ∈ E n :=
      hmap_sub ((ModuleTower.quotientsπ_eq_quotientsπ_iff K hK).mp hw')
    have heq : x - φ w = (x - φ (v n)) - (φ w - φ (v n)) := by abel
    rw [heq]
    exact sub_mem (hv n) h₂
  have hbij : Function.Bijective Φlin := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective Φlin hbij, fun v₀ => ?_, fun t n v hv => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply]
    show Φ (ModuleTower.toLimQuotients K hK v₀) = φ v₀
    apply huniq (hΦ _)
    intro n w hw
    have hw' : ModuleTower.quotientsπ K hK n w = ModuleTower.quotientsπ K hK n v₀ := by
      rw [hw]
      exact LinearMap.congr_fun (ModuleTower.limπ_comp_toLimQuotients K hK n) v₀
    have h₂ : φ w - φ v₀ ∈ E n :=
      hmap_sub ((ModuleTower.quotientsπ_eq_quotientsπ_iff K hK).mp hw')
    have heq : φ v₀ - φ w = -(φ w - φ v₀) := by abel
    rw [heq]
    exact neg_mem h₂
  · simp only [LinearEquiv.ofBijective_apply]
    show Φ t - φ v ∈ E n
    exact hΦ t n v hv

end HodgeAtoms

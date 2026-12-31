module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public section

open TauCeti

namespace HodgeAtoms

/-- A linear map into a product, each of whose components kills some step of a decreasing filtration,
extends to the limit of the quotients. Every point of the limit has, for each `n`, a representative
that computes all components which already vanish on the `n`-th step. -/
@[blueprint "quotient_tower_slicewise_extension"]
theorem quotientTower_exists_slicewise_extension {R M S : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (K : ℕ → Submodule R M) (hK : Antitone K) (P : S → Type*)
    [∀ s, AddCommGroup (P s)] [∀ s, Module R (P s)] (φ : M →ₗ[R] ∀ s, P s)
    (hφ : ∀ s, ∃ n, ∀ x ∈ K n, φ x s = 0) :
    ∃ Φ : (ModuleTower.quotients K hK).lim →ₗ[R] ∀ s, P s,
      (∀ x, Φ (ModuleTower.toLimQuotients K hK x) = φ x) ∧
      ∀ t n, ∃ x, ModuleTower.quotientsπ K hK n x = (ModuleTower.quotients K hK).limπ n t ∧
        ∀ s, (∀ y ∈ K n, φ y s = 0) → Φ t s = φ x s := by
  choose k hk using hφ
  let φs (s : S) : M →ₗ[R] P s := (LinearMap.proj s).comp φ
  have hker (s : S) : K (k s) ≤ LinearMap.ker (φs s) := fun x hx => hk s x hx
  let Φ : (ModuleTower.quotients K hK).lim →ₗ[R] ∀ s, P s :=
    LinearMap.pi fun s =>
      (ModuleTower.quotientsLift K hK (k s) (φs s) (hker s)).comp
        ((ModuleTower.quotients K hK).limπ (k s))
  -- a representative at level `k s` computes the component `s`
  have hrep (t : (ModuleTower.quotients K hK).lim) (s : S) (x : M)
      (hx : ModuleTower.quotientsπ K hK (k s) x = (ModuleTower.quotients K hK).limπ (k s) t) :
      Φ t s = φ x s :=
    (congrArg (ModuleTower.quotientsLift K hK (k s) (φs s) (hker s)) hx.symm).trans
      (ModuleTower.quotientsLift_quotientsπ K hK (k s) (φs s) (hker s) x)
  refine ⟨Φ, fun x => funext fun s => hrep _ s x ?_, fun t n => ?_⟩
  · exact (LinearMap.congr_fun (ModuleTower.limπ_comp_toLimQuotients K hK (k s)) x).symm
  · obtain ⟨x, hx⟩ := ModuleTower.quotientsπ_surjective K hK n
      ((ModuleTower.quotients K hK).limπ n t)
    refine ⟨x, hx, fun s hs => ?_⟩
    obtain ⟨y, hy⟩ := ModuleTower.quotientsπ_surjective K hK (max n (k s))
      ((ModuleTower.quotients K hK).limπ (max n (k s)) t)
    have hn := ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left n (k s)) hy
    have hks := ModuleTower.quotientsπ_eq_limπ_of_le (le_max_right n (k s)) hy
    have hxy : y - x ∈ K n :=
      (ModuleTower.quotientsπ_eq_quotientsπ_iff K hK).mp (hn.trans hx.symm)
    have h0 : φ y s - φ x s = 0 := by
      rw [← Pi.sub_apply, ← map_sub]
      exact hs _ hxy
    exact (hrep t s y hks).trans (sub_eq_zero.mp h0)

end HodgeAtoms

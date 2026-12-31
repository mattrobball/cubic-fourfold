module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.quotient_tower_slicewise_extension
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public section

open TauCeti

namespace HodgeAtoms

/-- A linear map from a filtered module to a Fourier target piece extends to the limit of the
quotients as soon as, for every curve exponent and bulk monomial, some level of the filtration is
sent to zero at that exponent and monomial for all ramified exponents. -/
@[blueprint "fourier_target_positive_piece_lim_extension"]
theorem fourierTargetPositivePiece_exists_lim_extension {F L J : Type} [TopologicalSpace F]
    {V : Type} [AddCommGroup V] [Module ℂ V] (K : ℕ → Submodule ℂ V) (hK : Antitone K)
    (allowed : L × ℤ → Prop) (weight : L × ℤ → ℤ) (bulk : J → ℤ) (w : ℤ)
    (φ : V →ₗ[ℂ] fourierTargetPositivePiece F L J allowed weight bulk w)
    (hφ : ∀ (l : L) (m : J →₀ ℕ), ∃ n, ∀ x ∈ K n, ∀ t : ℤ, (φ x).val (l, t) m = 0) :
    ∃ Φ : (ModuleTower.quotients K hK).lim →ₗ[ℂ]
        fourierTargetPositivePiece F L J allowed weight bulk w,
      (∀ x, Φ (ModuleTower.toLimQuotients K hK x) = φ x) ∧
      ∀ t n, ∃ x, ModuleTower.quotientsπ K hK n x = (ModuleTower.quotients K hK).limπ n t ∧
        ∀ (l : L) (m : J →₀ ℕ), (∀ y ∈ K n, ∀ k : ℤ, (φ y).val (l, k) m = 0) →
          ∀ k : ℤ, (Φ t).val (l, k) m = (φ x).val (l, k) m := by
  let ψ : V →ₗ[ℂ] ∀ _ : L × (J →₀ ℕ), ℤ → Polynomial (OrdinaryCohomologyRing F ℂ) :=
    { toFun := fun x s k => (φ x).val (s.1, k) s.2
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  obtain ⟨Ψ, hΨ, happ⟩ := quotientTower_exists_slicewise_extension K hK
    (fun _ : L × (J →₀ ℕ) => ℤ → Polynomial (OrdinaryCohomologyRing F ℂ)) ψ
    (fun s => (hφ s.1 s.2).imp fun n hn x hx => funext fun k => hn x hx k)
  -- the slice of the limit value at `(l, m)` is the slice of the value of one element
  have hslice (t : (ModuleTower.quotients K hK).lim) (l : L) (m : J →₀ ℕ) :
      ∃ x, ∀ k : ℤ, Ψ t (l, m) k = (φ x).val (l, k) m := by
    obtain ⟨n, hn⟩ := hφ l m
    obtain ⟨x, -, hx⟩ := happ t n
    exact ⟨x, fun k => congrFun (hx (l, m) fun y hy => funext fun k => hn y hy k) k⟩
  have hmem (t : (ModuleTower.quotients K hK).lim) :
      (fun (l : L × ℤ) (m : J →₀ ℕ) => Ψ t (l.1, m) l.2) ∈
        fourierTargetPositivePiece F L J allowed weight bulk w := by
    refine mem_fourierTargetPositivePiece_iff.mpr ⟨fun l m h => ?_, fun l m => ?_,
      fun l m k n h => ?_⟩
    · obtain ⟨x, hx⟩ := hslice t l.1 m
      exact (hx l.2).trans ((mem_fourierTargetPositivePiece_iff.mp (φ x).property).1 l m h)
    · obtain ⟨x, hx⟩ := hslice t l m
      obtain ⟨b, hb⟩ := (mem_fourierTargetPositivePiece_iff.mp (φ x).property).2.1 l m
      exact ⟨b, fun k hk => (hx k).trans (hb k hk)⟩
    · obtain ⟨x, hx⟩ := hslice t l.1 m
      refine (mem_fourierTargetPositivePiece_iff.mp (φ x).property).2.2 l m k n ?_
      rw [← hx l.2]
      exact h
  refine ⟨
    { toFun := fun t => ⟨fun l m => Ψ t (l.1, m) l.2, hmem t⟩
      map_add' := fun t u => Subtype.ext (funext fun l => funext fun m => by
        change Ψ (t + u) (l.1, m) l.2 = Ψ t (l.1, m) l.2 + Ψ u (l.1, m) l.2
        rw [map_add]; rfl)
      map_smul' := fun c t => Subtype.ext (funext fun l => funext fun m => by
        change Ψ (c • t) (l.1, m) l.2 = c • Ψ t (l.1, m) l.2
        rw [map_smul]; rfl) }, fun x => ?_, fun t n => ?_⟩
  · exact Subtype.ext (funext fun l => funext fun m =>
      congrFun (congrFun (hΨ x) (l.1, m)) l.2)
  · obtain ⟨x, hx, h⟩ := happ t n
    exact ⟨x, hx, fun l m hlm k =>
      congrFun (h (l, m) fun y hy => funext fun k => hlm y hy k) k⟩

end HodgeAtoms

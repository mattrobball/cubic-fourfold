module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite locally free sheaf `E` of constant rank `ρ` on a scheme `U₀` is trivialized by an
open cover by schemes on which its pullback is free of rank `ρ`. -/
@[blueprint "def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.frame_open_cover"]
theorem frame_open_cover {U₀ : Scheme.{u}} (E : FiniteLocallyFreeSheaf U₀) (ρ : ℕ)
    (hE : FiniteLocallyFreeSheaf.isConstantRank U₀ ρ E) :
    ∃ 𝒰 : U₀.OpenCover.{u + 1},
      ∀ j : 𝒰.I₀, ∃ (I : Type u) (_ : Finite I), Nat.card I = ρ ∧
        Nonempty ((FiniteLocallyFreeSheaf.pullback (𝒰.f j)).obj E ≅
          FiniteLocallyFreeSheaf.free (𝒰.X j) I) := by
  classical
  have hRank : ∀ t : U₀, E.rank t = ρ :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff E ρ).mp hE
  have hEfl : Scheme.Modules.isFiniteLocallyFree U₀ E.obj := E.property
  obtain ⟨𝒱, h𝒱⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp hEfl
  -- Drop empty members so the rank comparison has a point, and lift the index to universe `u + 1`.
  let J := {i : 𝒱.I₀ // Nonempty (𝒱.X i)}
  refine ⟨Scheme.Cover.mkOfCovers (ULift.{u + 1, u} J)
      (fun j => 𝒱.X j.down) (fun j => 𝒱.f j.down)
      (fun t => by
        obtain ⟨i, w, hw⟩ := 𝒱.exists_eq t
        exact ⟨ULift.up ⟨i, ⟨w⟩⟩, w, hw⟩)
      (fun j => 𝒱.map_prop j.down), ?_⟩
  intro j
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 j.down
  have : Finite I := hI
  obtain ⟨x⟩ := j.down.2
  let e' : ((FiniteLocallyFreeSheaf.pullback (𝒱.f j.down)).obj E).obj ≅
      (FiniteLocallyFreeSheaf.free (𝒱.X j.down) I).obj :=
    CategoryTheory.eqToIso
        (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)
      ≪≫ e ≪≫
      (CategoryTheory.eqToIso
        (FiniteLocallyFreeSheaf.free_obj _ _)).symm
  have hcard : Nat.card I = ρ := by
    have h1 := FiniteLocallyFreeSheaf.rank_pullback_apply (𝒱.f j.down) E x
    rw [hRank] at h1
    have h2 := FiniteLocallyFreeSheaf.rank_eq_of_iso e'
    have h3 := congrFun (congrArg DFunLike.coe h2) x
    rw [FiniteLocallyFreeSheaf.rank_free_apply] at h3
    rw [← h3, h1]
  refine ⟨I, hI, hcard, ?_⟩
  exact ⟨ObjectProperty.isoMk _ e'⟩

end HodgeAtoms.Stack

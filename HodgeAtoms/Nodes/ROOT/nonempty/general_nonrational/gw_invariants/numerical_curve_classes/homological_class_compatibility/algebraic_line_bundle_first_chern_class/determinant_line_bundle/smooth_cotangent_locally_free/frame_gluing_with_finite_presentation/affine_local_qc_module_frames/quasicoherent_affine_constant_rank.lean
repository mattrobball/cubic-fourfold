module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry

/-- Step 1: affine finite presentation together with principal-neighborhood finite free data
makes a quasi-coherent sheaf finite locally free, via finite projectivity of its affine
section modules. The rank is not claimed here; see `quasicoherent_affine_rank_transfer`. -/
@[blueprint "quasicoherent_affine_constant_rank"]
theorem quasicoherent_affine_constant_rank
    (Y : Scheme)
    [∀ V : Y.Opens, HasWeakSheafify ((Opens.grothendieckTopology Y).over V) AddCommGrpCat]
    [∀ V : Y.Opens, ((Opens.grothendieckTopology Y).over V).WEqualsLocallyBijective AddCommGrpCat]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type*} (U : ι → Y.affineOpens)
    (hcover : (⨆ i, (U i : Y.Opens)) = ⊤) (d : ℕ)
    (hfp : ∀ i, Module.FinitePresentation
      Γ(Y, (U i : Y.Opens)) Γ(M, (U i : Y.Opens)))
    (hlocal : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      ∃ r : Γ(Y, (U i : Y.Opens)), r ∉ p.asIdeal ∧
        Module.Finite (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.Free (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.finrank (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) = d) :
    ∃ E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y, E.obj = M := by
  classical
  have hfiniteProjective : ∀ i,
      Module.Finite Γ(Y, (U i : Y.Opens)) Γ(M, (U i : Y.Opens)) ∧
        Module.Projective Γ(Y, (U i : Y.Opens)) Γ(M, (U i : Y.Opens)) := by
    intro i
    let R := Γ(Y, (U i : Y.Opens))
    let N := Γ(M, (U i : Y.Opens))
    letI : Module.FinitePresentation R N := hfp i
    have hfreeLocus : Module.freeLocus R N = Set.univ := by
      ext p
      simp only [Set.mem_univ, iff_true]
      obtain ⟨r, hr, _, hfree, _⟩ := hlocal i p
      have hprojectiveAway : Module.Projective (Localization.Away r)
          (LocalizedModule.Away r N) := by
        letI : Module.Free (Localization.Away r) (LocalizedModule.Away r N) := hfree
        infer_instance
      have hbasic : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆
          Module.freeLocus R N := Module.basicOpen_subset_freeLocus_iff.mpr hprojectiveAway
      apply hbasic
      change r ∉ p.asIdeal
      exact hr
    have hprojective : Module.Projective R N :=
      Module.freeLocus_eq_univ_iff.mp hfreeLocus
    exact ⟨inferInstance, hprojective⟩
  have hlocallyFree : Scheme.Modules.isFiniteLocallyFree Y M :=
    AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_finite_projective_sections
      M (fun i => (U i : Y.Opens)) (fun i => (U i).property) hcover hfiniteProjective
  exact ⟨⟨M, hlocallyFree⟩, rfl⟩

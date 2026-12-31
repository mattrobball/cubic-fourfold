module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u

/-- The common refinement of an étale cover of `T` and the pullback along `t : T ⟶ T'` of an
étale cover of `T'` is an fppf covering sieve of `T`. -/
theorem refinedCover_sieve_mem {T T' : Scheme.{u}} (t : T ⟶ T')
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T)
    (𝒰' : Scheme.Cover.{u} Scheme.etalePrecoverage T') :
    Sieve.ofArrows (fun ij : 𝒰.I₀ × 𝒰'.I₀ => pullback (𝒰'.f ij.2) ((𝒰.f ij.1) ≫ t))
      (fun ij => pullback.snd (𝒰'.f ij.2) ((𝒰.f ij.1) ≫ t) ≫ 𝒰.f ij.1) ∈
      Scheme.fppfTopology T := by
  refine Scheme.fppfTopology.transitive (cover_sieve_mem_fppf 𝒰) _ ?_
  intro Y f hf
  simp only [Sieve.mem_ofArrows_iff] at hf
  obtain ⟨i, hi, rfl⟩ := hf
  have hEq : Sieve.ofArrows (fun j : 𝒰'.I₀ => pullback (𝒰'.f j) ((𝒰.f i) ≫ t))
      (fun j => pullback.snd (𝒰'.f j) ((𝒰.f i) ≫ t)) =
      (Sieve.ofArrows 𝒰'.X 𝒰'.f).pullback ((𝒰.f i) ≫ t) := by
    ext W g
    simp only [Sieve.mem_ofArrows_iff, Sieve.pullback_apply]
    constructor
    · rintro ⟨j, h, rfl⟩
      exact ⟨j, h ≫ pullback.fst _ _,
        by simp only [Category.assoc, pullback.condition]⟩
    · rintro ⟨j, h, hh⟩
      exact ⟨j, pullback.lift h g hh.symm, (pullback.lift_snd _ _ _).symm⟩
  have hcov : Sieve.ofArrows (fun j : 𝒰'.I₀ => pullback (𝒰'.f j) ((𝒰.f i) ≫ t))
      (fun j => pullback.snd (𝒰'.f j) ((𝒰.f i) ≫ t)) ∈ Scheme.fppfTopology (𝒰.X i) := by
    rw [hEq]
    exact Scheme.fppfTopology.pullback_stable _ (cover_sieve_mem_fppf 𝒰')
  have hmain : Sieve.pullback (𝒰.f i)
      (Sieve.ofArrows (fun ij : 𝒰.I₀ × 𝒰'.I₀ => pullback (𝒰'.f ij.2) ((𝒰.f ij.1) ≫ t))
        (fun ij => pullback.snd (𝒰'.f ij.2) ((𝒰.f ij.1) ≫ t) ≫ 𝒰.f ij.1)) ∈
      Scheme.fppfTopology (𝒰.X i) := by
    refine Scheme.fppfTopology.transitive hcov _ ?_
    intro W g hg
    simp only [Sieve.mem_ofArrows_iff] at hg
    obtain ⟨j, h, rfl⟩ := hg
    rw [← Sieve.pullback_comp, Category.assoc, Sieve.pullback_comp]
    have htop : Sieve.pullback (pullback.snd (𝒰'.f j) ((𝒰.f i) ≫ t) ≫ 𝒰.f i)
        (Sieve.ofArrows (fun ij : 𝒰.I₀ × 𝒰'.I₀ => pullback (𝒰'.f ij.2) ((𝒰.f ij.1) ≫ t))
          (fun ij => pullback.snd (𝒰'.f ij.2) ((𝒰.f ij.1) ≫ t) ≫ 𝒰.f ij.1)) = ⊤ := by
      ext W' g'
      constructor
      · intro _
        trivial
      · intro _
        simp only [Sieve.pullback_apply, Sieve.mem_ofArrows_iff]
        exact ⟨⟨i, j⟩, g', rfl⟩
    rw [htop]
    exact Scheme.fppfTopology.pullback_stable _ (Scheme.fppfTopology.top_mem' _)
  rw [Sieve.pullback_comp]
  exact Scheme.fppfTopology.pullback_stable _ hmain

end HodgeAtoms

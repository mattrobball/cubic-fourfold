module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.star_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.fan_star_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.omitted_faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.primitive_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.side_split

/-!
# The common smooth star subdivision of two exchanged subdivisions

Two regular subdivisions `Γ`, `Γ'` of a cone complex, related over every cell by an exchange of the
cones containing a cone `τ` by the cones containing a cone `τ'`, have the same smooth star
subdivision along `τ` and along `τ'` when the sums of the primitive generators of `τ` and `τ'`
agree.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

variable {K : ConeComplex.{u}} {c₀ : K.Cell}

/-- A subdivision is determined by its fans. -/
theorem ConeComplex.Subdivision.eq_of_fan_eq {Δ Δ' : K.Subdivision}
    (h : ∀ c, Δ.fan c = Δ'.fan c) : Δ = Δ' := by
  obtain ⟨f, _, _⟩ := Δ
  obtain ⟨f', _, _⟩ := Δ'
  obtain rfl : f = f' := funext h
  rfl

/-- The fans of a smooth star subdivision at `(c₀, τ)`: over a cell with `c₀` as a face it is the
star subdivision along the extension by zero of `τ`. -/
theorem ConeComplex.Subdivision.IsSmoothStarSubdivisionAt.fan_eq {Δ' Δ : K.Subdivision}
    {hΔ : ∀ c, (Δ.fan c).IsRegular} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    {hτ : τ ∈ (Δ.fan c₀).cones} {hτne : τ ≠ ⊥} {hτpos : ∃ v ∈ τ, ∀ r, 0 < v r}
    (H : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos) {c : K.Cell}
    (h : K.rays c₀ ⊆ K.rays c) (hface : K.faceLE c₀ c)
    (hmem : τ.map (ConeComplex.faceExtend h) ∈ (Δ.fan c).cones) :
    Δ'.fan c = (Δ.fan c).starSubdivisionAlong (hΔ c) hmem := by
  refine (((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hτne hτpos).1 H c).1
    h hface _ hmem ?_ ?_)
  · rintro _ ⟨y, -, rfl⟩ r hr
    exact ConeComplex.faceExtend_apply_eq_zero h y hr
  · ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      change LinearMap.funLeft ℝ ℝ (Set.inclusion h) (ConeComplex.faceExtend h y') ∈ τ
      rwa [ConeComplex.funLeft_faceExtend]
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, ConeComplex.funLeft_faceExtend h y⟩

/-- Over a cell without `c₀` as a face a smooth star subdivision at `(c₀, τ)` changes nothing. -/
theorem ConeComplex.Subdivision.IsSmoothStarSubdivisionAt.fan_eq_of_not {Δ' Δ : K.Subdivision}
    {hΔ : ∀ c, (Δ.fan c).IsRegular} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    {hτ : τ ∈ (Δ.fan c₀).cones} {hτne : τ ≠ ⊥} {hτpos : ∃ v ∈ τ, ∀ r, 0 < v r}
    (H : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos) {c : K.Cell}
    (hface : ¬ K.faceLE c₀ c) : Δ'.fan c = Δ.fan c :=
  ((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hτne hτpos).1 H c).2
    fun ⟨_, h, _⟩ => hface h

/-- A subdivision with these fans is a smooth star subdivision at `(c₀, τ)`. -/
theorem ConeComplex.Subdivision.isSmoothStarSubdivisionAt_of_fan_eq {Δ' Δ : K.Subdivision}
    {hΔ : ∀ c, (Δ.fan c).IsRegular} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    (hτ : τ ∈ (Δ.fan c₀).cones) (hτne : τ ≠ ⊥) (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r)
    (H : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      ∀ hmem : τ.map (ConeComplex.faceExtend h) ∈ (Δ.fan c).cones,
        Δ'.fan c = (Δ.fan c).starSubdivisionAlong (hΔ c) hmem)
    (H' : ∀ c, ¬ K.faceLE c₀ c → Δ'.fan c = Δ.fan c) :
    Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos := by
  have hsub := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1
  refine (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hτne hτpos).2
    fun c => ⟨fun h hface κ hκ hκ0 hκτ => ?_, fun hno => H' c fun hface => hno ?_⟩
  · have hκe : κ = τ.map (ConeComplex.faceExtend h) := by
      rw [← hκτ, ConeComplex.map_faceExtend_restrict h hκ0]
    subst hκe
    exact H c h hface hκ
  · have h := hsub c c₀ hface
    obtain ⟨-, h', t, ht0, htτ, hle⟩ :=
      (ConeComplex.contains_copy_iff h hface (τ := τ)).2 (le_refl _)
    have hte : t = τ.map (ConeComplex.faceExtend h) := by
      rw [← htτ, ConeComplex.map_faceExtend_restrict h' ht0]
    refine ⟨h', hface, t, ?_, ht0, htτ⟩
    rw [hte]
    exact (ConeComplex.Subdivision.map_faceExtend_mem_iff h hface).2 hτ

variable {Γ Γ' : K.Subdivision} {ι : Type*} [Fintype ι] {n : ι → K.rays c₀ → ℤ} {A A' : Set ι}
  {τ τ' : PointedCone ℝ (K.rays c₀ → ℝ)} {m : K.rays c₀ → ℤ}

/-- The common star subdivision over one cell. -/
theorem ConeComplex.Subdivision.starSubdivisionAlong_eq_of_exchange
    (hΓ : ∀ c, (Γ.fan c).IsRegular) (hΓ' : ∀ c, (Γ'.fan c).IsRegular)
    (hdisj : Disjoint A A')
    (hτA : τ = PointedCone.hull ℝ ((fun j => K.cellLattice c₀ (n j)) '' A))
    (hτA' : τ' = PointedCone.hull ℝ ((fun j => K.cellLattice c₀ (n j)) '' A'))
    (hτ : τ ∈ (Γ.fan c₀).cones) (hτ' : τ' ∈ (Γ'.fan c₀).cones)
    (hm : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) ((Γ.fan c₀).isToricCone hτ).fg,
      primitiveGenerator (Γ.fan c₀).lattice ((Γ.fan c₀).isToricCone hτ) ρ = m)
    (hm' : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ')
        ((Γ'.fan c₀).isToricCone hτ').fg,
      primitiveGenerator (Γ'.fan c₀).lattice ((Γ'.fan c₀).isToricCone hτ') ρ = m)
    {c : K.Cell} (h : K.rays c₀ ⊆ K.rays c) (hface : K.faceLE c₀ c)
    (hsplit : ∀ δ ∈ (Γ.fan c).cones, τ.map (ConeComplex.faceExtend h) ≤ δ →
      ∃ (I : Set ι) (b : PointedCone ℝ (K.rays c → ℝ)),
        δ = PointedCone.hull ℝ
          ((fun j => ConeComplex.faceExtend h (K.cellLattice c₀ (n j))) '' I) ⊔ b ∧
        ∀ j ∈ A, PointedCone.hull ℝ
          ((fun j => ConeComplex.faceExtend h (K.cellLattice c₀ (n j))) '' {k | k ≠ j}) ⊔ b ∈
            (Γ'.fan c).cones)
    (hsplit' : ∀ δ ∈ (Γ'.fan c).cones, τ'.map (ConeComplex.faceExtend h) ≤ δ →
      ∃ (I : Set ι) (b : PointedCone ℝ (K.rays c → ℝ)),
        δ = PointedCone.hull ℝ
          ((fun j => ConeComplex.faceExtend h (K.cellLattice c₀ (n j))) '' I) ⊔ b ∧
        ∀ j ∈ A', PointedCone.hull ℝ
          ((fun j => ConeComplex.faceExtend h (K.cellLattice c₀ (n j))) '' {k | k ≠ j}) ⊔ b ∈
            (Γ.fan c).cones)
    (hcompl : ∀ δ, (δ ∈ (Γ.fan c).cones ∧ ¬ τ.map (ConeComplex.faceExtend h) ≤ δ) ↔
      (δ ∈ (Γ'.fan c).cones ∧ ¬ τ'.map (ConeComplex.faceExtend h) ≤ δ))
    (hmem : τ.map (ConeComplex.faceExtend h) ∈ (Γ.fan c).cones)
    (hmem' : τ'.map (ConeComplex.faceExtend h) ∈ (Γ'.fan c).cones) :
    (Γ.fan c).starSubdivisionAlong (hΓ c) hmem = (Γ'.fan c).starSubdivisionAlong (hΓ' c) hmem' := by
  have hA : τ.map (ConeComplex.faceExtend h) = PointedCone.hull ℝ
      ((fun j => ConeComplex.faceExtend h (K.cellLattice c₀ (n j))) '' A) := by
    rw [hτA, map_hull_image]
  have hA' : τ'.map (ConeComplex.faceExtend h) = PointedCone.hull ℝ
      ((fun j => ConeComplex.faceExtend h (K.cellLattice c₀ (n j))) '' A') := by
    rw [hτA', map_hull_image]
  rw [hA] at hsplit
  rw [hA'] at hsplit'
  rw [hA, hA'] at hcompl
  exact starSubdivisionAlong_eq_of_swap (hΓ c) (hΓ' c) hdisj hsplit hsplit' hcompl hmem hmem'
    hA hA' rfl rfl
    ((ConeComplex.Subdivision.sum_primitiveGenerator_faceExtend h hface hτ hmem rfl hm.symm
      rfl).trans
      (ConeComplex.Subdivision.sum_primitiveGenerator_faceExtend h hface hτ' hmem' rfl hm'.symm
        rfl).symm)

/-- Star subdividing at a ray changes nothing. -/
theorem ConeComplex.Subdivision.IsSmoothStarSubdivisionAt.eq_of_ray {Δ' Δ : K.Subdivision}
    {hΔ : ∀ c, (Δ.fan c).IsRegular} {hτ : τ ∈ (Δ.fan c₀).cones} {hτne : τ ≠ ⊥}
    {hτpos : ∃ v ∈ τ, ∀ r, 0 < v r}
    (H : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos)
    (hm : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) ((Δ.fan c₀).isToricCone hτ).fg,
      primitiveGenerator (Δ.fan c₀).lattice ((Δ.fan c₀).isToricCone hτ) ρ = m)
    (hτm : τ = PointedCone.hull ℝ {K.cellLattice c₀ m}) : Δ' = Δ := by
  have hsub := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1
  refine ConeComplex.Subdivision.eq_of_fan_eq fun c => ?_
  by_cases hface : K.faceLE c₀ c
  · have h := hsub c c₀ hface
    have hmem := (ConeComplex.Subdivision.map_faceExtend_mem_iff (Δ := Δ) h hface).2 hτ
    rw [H.fan_eq h hface hmem]
    have hw := ConeComplex.Subdivision.sum_primitiveGenerator_faceExtend h hface hτ hmem rfl
      hm.symm rfl
    have hm0 : K.cellLattice c₀ m ≠ 0 := by
      intro h0
      refine hτne ?_
      rw [hτm, h0]
      exact Submodule.span_zero_singleton _
    refine starSubdivisionAlong_ray (hΔ c) hmem rfl ?_ ?_
    · rw [hw]
      have h1 : τ.map (ConeComplex.faceExtend h) =
          (PointedCone.hull ℝ ((fun x => x) '' {K.cellLattice c₀ m})).map
            (ConeComplex.faceExtend h) := by
        rw [Set.image_id', ← hτm]
      rw [h1, map_hull_image, Set.image_singleton]
    · rw [hw]
      intro h0
      refine hm0 ?_
      rw [← ConeComplex.funLeft_faceExtend h (K.cellLattice c₀ m), h0, map_zero]
  · exact H.fan_eq_of_not hface

end HodgeAtoms

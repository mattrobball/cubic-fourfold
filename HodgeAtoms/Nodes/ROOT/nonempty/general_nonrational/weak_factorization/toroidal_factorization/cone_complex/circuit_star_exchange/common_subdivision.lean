module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.star_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.omitted_faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.side_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.exchange_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.common_star

/-!
# The common smooth star subdivision of the two sides of a circuit

Two regular subdivisions which differ by exchanging the lower star of a circuit for its upper star
have a common smooth star subdivision, with center the common sum of the generators on both sides.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c₀ : K.Cell}
  {σ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {ι : Type*} [Fintype ι]
  {n : ι → K.rays c₀ → ℤ} {w ρ ρ' : ι → ℝ} {A A' : Set ι}
  {τ τ' : PointedCone ℝ (K.rays c₀ → ℝ)} {m : K.rays c₀ → ℤ} {Γ Γ' : K.Subdivision}

/-- Subdivisions related by the exchange of the two stars of a circuit have the same star
subdivision over each cell with the cell of the circuit as a face. -/
theorem ConeComplex.Cobordism.starSubdivisionAlong_eq_of_sides
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hσg : σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c₀ (n i), w i)))
    (hu : ((0 : K.rays c₀ → ℝ), (-1 : ℝ)) = ∑ j, ρ j • (K.cellLattice c₀ (n j), w j))
    (hu' : ((0 : K.rays c₀ → ℝ), (1 : ℝ)) = ∑ j, ρ' j • (K.cellLattice c₀ (n j), w j))
    (hA : ∀ j ∈ A, 0 < ρ j ∧ ρ' j < 0) (hA' : ∀ j ∈ A', 0 < ρ' j ∧ ρ j < 0)
    (hτA : τ = PointedCone.hull ℝ ((fun j => K.cellLattice c₀ (n j)) '' A))
    (hτA' : τ' = PointedCone.hull ℝ ((fun j => K.cellLattice c₀ (n j)) '' A'))
    (hΓ : ∀ c, (Γ.fan c).IsRegular) (hΓ' : ∀ c, (Γ'.fan c).IsRegular)
    (hτ : τ ∈ (Γ.fan c₀).cones) (hτ' : τ' ∈ (Γ'.fan c₀).cones)
    (hm : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) ((Γ.fan c₀).isToricCone hτ).fg,
      primitiveGenerator (Γ.fan c₀).lattice ((Γ.fan c₀).isToricCone hτ) ρ = m)
    (hm' : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ')
        ((Γ'.fan c₀).isToricCone hτ').fg,
      primitiveGenerator (Γ'.fan c₀).lattice ((Γ'.fan c₀).isToricCone hτ') ρ = m)
    {c : K.Cell}
    (H : {δ ∈ (Γ.fan c).cones |
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ)} = {δ |
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
          (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
          s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
          ∃ γ ∈ fanBoundaryCones
              (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, -1),
            (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
              (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
              t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
            ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
              δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
                a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))})
    (H' : {δ ∈ (Γ'.fan c).cones |
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ δ)} = {δ |
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
          (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
          s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
          ∃ γ ∈ fanBoundaryCones
              (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, 1),
            (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
              (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
              t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
            ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
              δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
                a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))})
    (Hc : {δ ∈ (Γ.fan c).cones | ¬
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ)} =
      {δ ∈ (Γ'.fan c).cones | ¬
          (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
            (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
            t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ δ)})
    (h : K.rays c₀ ⊆ K.rays c) (hface : K.faceLE c₀ c)
    (hmem : τ.map (ConeComplex.faceExtend h) ∈ (Γ.fan c).cones)
    (hmem' : τ'.map (ConeComplex.faceExtend h) ∈ (Γ'.fan c).cones) :
    (Γ.fan c).starSubdivisionAlong (hΓ c) hmem = (Γ'.fan c).starSubdivisionAlong (hΓ' c) hmem' := by
  have hs : ∀ δ,
      (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
        (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
        s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
        ∃ γ ∈ fanBoundaryCones
            (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, -1),
          (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
            (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
            t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
          ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
            δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
              a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) → δ ∈ (Γ.fan c).cones :=
    fun δ hδ => ((Set.ext_iff.1 H δ).2 hδ).1
  have hs' : ∀ δ,
      (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
        (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
        s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
        ∃ γ ∈ fanBoundaryCones
            (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, 1),
          (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
            (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
            t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
          ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
            δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
              a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) → δ ∈ (Γ'.fan c).cones :=
    fun δ hδ => ((Set.ext_iff.1 H' δ).2 hδ).1
  refine ConeComplex.Subdivision.starSubdivisionAlong_eq_of_exchange hΓ hΓ' ?_ hτA hτA' hτ hτ' hm
    hm' h hface (fun δ hδ hle => ?_) (fun δ hδ hle => ?_) (fun δ => ?_) hmem hmem'
  · exact Set.disjoint_left.2 fun j hj hj' => (hA j hj).1.not_gt (hA' j hj').2
  · refine ConeComplex.Cobordism.exists_split_of_side (B := B) (z := -1)
      (Φ' := (Γ'.fan c).cones) h hface hg hσg hu (fun j hj => (hA j hj).1) hτA'
      ((Set.ext_iff.1 H δ).1 ⟨hδ, (ConeComplex.contains_copy_iff h hface).2 hle⟩)
      (fun δ' hδ' => hs' δ' ?_) fun j hj => (hA' j hj).2
    rw [neg_neg] at hδ'
    exact hδ'
  · exact ConeComplex.Cobordism.exists_split_of_side (B := B) (z := 1)
      (Φ' := (Γ.fan c).cones) h hface hg hσg hu' (fun j hj => (hA' j hj).1) hτA
      ((Set.ext_iff.1 H' δ).1 ⟨hδ, (ConeComplex.contains_copy_iff h hface).2 hle⟩)
      hs fun j hj => (hA j hj).2
  · rw [← ConeComplex.contains_copy_iff h hface, ← ConeComplex.contains_copy_iff h hface]
    exact Set.ext_iff.1 Hc δ

/-- Subdivisions related by the exchange of the two stars of a circuit have a common smooth star
subdivision. -/
theorem ConeComplex.Cobordism.exists_common_star
    (hg : LinearIndependent ℝ fun i => (K.cellLattice c₀ (n i), w i))
    (hσg : σ = PointedCone.hull ℝ (Set.range fun i => (K.cellLattice c₀ (n i), w i)))
    (hu : ((0 : K.rays c₀ → ℝ), (-1 : ℝ)) = ∑ j, ρ j • (K.cellLattice c₀ (n j), w j))
    (hu' : ((0 : K.rays c₀ → ℝ), (1 : ℝ)) = ∑ j, ρ' j • (K.cellLattice c₀ (n j), w j))
    (hA : ∀ j ∈ A, 0 < ρ j ∧ ρ' j < 0) (hA' : ∀ j ∈ A', 0 < ρ' j ∧ ρ j < 0)
    (hτA : τ = PointedCone.hull ℝ ((fun j => K.cellLattice c₀ (n j)) '' A))
    (hτA' : τ' = PointedCone.hull ℝ ((fun j => K.cellLattice c₀ (n j)) '' A'))
    (hΓ : ∀ c, (Γ.fan c).IsRegular) (hΓ' : ∀ c, (Γ'.fan c).IsRegular)
    (hτ : τ ∈ (Γ.fan c₀).cones) (hτ' : τ' ∈ (Γ'.fan c₀).cones)
    (hm : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) ((Γ.fan c₀).isToricCone hτ).fg,
      primitiveGenerator (Γ.fan c₀).lattice ((Γ.fan c₀).isToricCone hτ) ρ = m)
    (hm' : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ')
        ((Γ'.fan c₀).isToricCone hτ').fg,
      primitiveGenerator (Γ'.fan c₀).lattice ((Γ'.fan c₀).isToricCone hτ') ρ = m)
    (H : ∀ c, {δ ∈ (Γ.fan c).cones |
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ)} =
        {δ |
            (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
              (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
              s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
              ∃ γ ∈ fanBoundaryCones
                  (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, -1),
                (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
                  (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
                  t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
                ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
                  δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
                    a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))} ∧
      {δ ∈ (Γ'.fan c).cones |
          (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
            (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
            t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ δ)} = {δ |
          (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
            (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
            s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
            ∃ γ ∈ fanBoundaryCones
                (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, 1),
              (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
                (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
                t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
              ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
                δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
                  a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))} ∧
      {δ ∈ (Γ.fan c).cones | ¬
          (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
            (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
            t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ)} =
        {δ ∈ (Γ'.fan c).cones | ¬
            (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
              (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
              t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ δ)})
    (hne : τ ≠ ⊥) (hne' : τ' ≠ ⊥) (hpos : ∃ x ∈ τ, ∀ j, 0 < x j) (hpos' : ∃ x ∈ τ', ∀ j, 0 < x j) :
    ∃ Γ'' : K.Subdivision, (∀ c, (Γ''.fan c).IsRegular) ∧
      Γ''.IsSmoothStarSubdivisionAt Γ hΓ c₀ τ hτ hne hpos ∧
      Γ''.IsSmoothStarSubdivisionAt Γ' hΓ' c₀ τ' hτ' hne' hpos' := by
  obtain ⟨Γ'', hreg, h1⟩ :=
    ConeComplex.Subdivision.exists_isSmoothStarSubdivisionAt hΓ c₀ τ hτ hne hpos
  refine ⟨Γ'', hreg, h1, ConeComplex.Subdivision.isSmoothStarSubdivisionAt_of_fan_eq hτ' hne' hpos'
    (fun c h hface hmem' => ?_) fun c hface => ?_⟩
  · have hmem := (ConeComplex.Subdivision.map_faceExtend_mem_iff (Δ := Γ) h hface).2 hτ
    exact (h1.fan_eq h hface hmem).trans
      (ConeComplex.Cobordism.starSubdivisionAlong_eq_of_sides hg hσg hu hu' hA hA' hτA hτA' hΓ hΓ'
        hτ hτ' hm hm' (H c).1 (H c).2.1 (H c).2.2 h hface hmem hmem')
  · refine (h1.fan_eq_of_not hface).trans (Fan.ext (Set.ext fun δ => ?_))
    have h2 := Set.ext_iff.1 (H c).2.2 δ
    exact ⟨fun h => (h2.1 ⟨h, fun h => hface h.1⟩).1, fun h => (h2.2 ⟨h, fun h => hface h.1⟩).1⟩

/-- The new ray of a smooth star subdivision is spanned by the sum of the primitive generators of
the center. -/
theorem ConeComplex.Subdivision.IsSmoothStarSubdivisionAt.ray_mem {Δ' Δ : K.Subdivision}
    {hΔ : ∀ c, (Δ.fan c).IsRegular} {hτ : τ ∈ (Δ.fan c₀).cones} {hτne : τ ≠ ⊥}
    {hτpos : ∃ v ∈ τ, ∀ r, 0 < v r}
    (H : Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos)
    (hm : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) ((Δ.fan c₀).isToricCone hτ).fg,
      primitiveGenerator (Δ.fan c₀).lattice ((Δ.fan c₀).isToricCone hτ) ρ = m) :
    PointedCone.hull ℝ {K.cellLattice c₀ m} ∈ (Δ'.fan c₀).cones := by
  have hrefl := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.1 c₀
  have hmem := (ConeComplex.Subdivision.map_faceExtend_mem_iff (Δ := Δ)
    (subset_rfl : K.rays c₀ ⊆ K.rays c₀) hrefl).2 hτ
  have hid : ConeComplex.faceExtend (subset_rfl : K.rays c₀ ⊆ K.rays c₀) = LinearMap.id :=
    LinearMap.ext fun x => ConeComplex.funLeft_faceExtend subset_rfl x
  have hτe : τ.map (ConeComplex.faceExtend (subset_rfl : K.rays c₀ ⊆ K.rays c₀)) = τ := by
    rw [hid]
    exact Submodule.map_id τ
  have key : ∀ (κ : PointedCone ℝ (K.rays c₀ → ℝ)) (hκ : κ ∈ (Δ.fan c₀).cones), κ = τ →
      PointedCone.hull ℝ {K.cellLattice c₀ m} ∈
        ((Δ.fan c₀).starSubdivisionAlong (hΔ c₀) hκ).cones := by
    rintro κ hκ rfl
    refine (mem_starSubdivisionAlong_iff (hΔ c₀) hκ hm.symm).2 (Or.inr
      ⟨κ, hκ, le_rfl, ⊥, ?_, fun h => hτne (le_bot_iff.1 h), (bot_sup_eq _).symm⟩)
    exact PointedCone.bot_isFaceOf_iff.2 ((Δ.fan c₀).isToricCone hκ).salient
  rw [H.fan_eq subset_rfl hrefl hmem]
  exact key _ hmem hτe

end HodgeAtoms

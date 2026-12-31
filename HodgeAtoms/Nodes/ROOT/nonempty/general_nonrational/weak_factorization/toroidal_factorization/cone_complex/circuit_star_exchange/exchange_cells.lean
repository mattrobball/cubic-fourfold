module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.omitted_faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.side_split
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The exchanged stars of a circuit, in terms of generators

The exchanged star of `σ` over a cell `c` in the vertical direction `z`: the projections of the
cones `γ + a` with `γ` a boundary cone of the copy of `σ` containing a copy of `τ` and `a` a cone of
the link. Its cones split as required for the comparison of star subdivisions, and over the cell of
`σ` it contains the projected facets of `σ`.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c₀ c : K.Cell}
  {ι : Type*} [Fintype ι] {g : ι → (K.rays c₀ → ℝ) × ℝ} {ρ : ι → ℝ} {z : ℝ}
  {σ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)} {A A' : Set ι}
  {τ τ' : PointedCone ℝ (K.rays c₀ → ℝ)}

/-- A cone of the exchanged star in the direction `z` is spanned by projected generators and a cone
`b`, which spans a cone of the exchanged star in the direction `-z` with the generators other than
`g j`, for each `j` with positive coefficient. -/
theorem ConeComplex.Cobordism.exists_split_of_side (h : K.rays c₀ ⊆ K.rays c)
    (hface : K.faceLE c₀ c)
    (hg : LinearIndependent ℝ g) (hσ : σ = PointedCone.hull ℝ (Set.range g))
    (hu : ((0 : K.rays c₀ → ℝ), z) = ∑ j, ρ j • g j) (hA : ∀ j ∈ A, 0 < ρ j)
    (hτA' : τ' = PointedCone.hull ℝ ((fun j => (g j).1) '' A'))
    {Φ' : Set (PointedCone ℝ (K.rays c → ℝ))} {δ : PointedCone ℝ (K.rays c → ℝ)}
    (hδ : K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
      (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
      s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
      ∃ γ ∈ fanBoundaryCones (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, z),
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧
            t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
        ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
          δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
            a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))
    (hΦ' : ∀ δ' : PointedCone ℝ (K.rays c → ℝ),
      (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
      (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
      s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
      ∃ γ ∈ fanBoundaryCones (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, -z),
        (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧
            t ≤ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
        ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
          δ' = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
            a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) → δ' ∈ Φ')
    (hA'eq : ∀ j ∈ A', ρ j < 0) :
    ∃ (I : Set ι) (b : PointedCone ℝ (K.rays c → ℝ)),
      δ = PointedCone.hull ℝ ((fun j => ConeComplex.faceExtend h (g j).1) '' I) ⊔ b ∧
      ∀ j ∈ A, PointedCone.hull ℝ
        ((fun j => ConeComplex.faceExtend h (g j).1) '' {k | k ≠ j}) ⊔ b ∈ Φ' := by
  obtain ⟨I, b, hδI, hb⟩ := ConeComplex.Cobordism.side_split (B := B) h hg hσ hu
    (P := fun κ => K.faceLE c₀ c ∧
      ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
        (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
        t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ κ)
    (P' := fun κ => K.faceLE c₀ c ∧
      ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
        (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
        t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ' ∧ t ≤ κ)
    (fun κ hκ => (ConeComplex.contains_copy_iff h hface).2 (by
      rw [hτA', map_hull_image]
      exact (Submodule.span_mono (Set.image_mono fun j hj => hA'eq j hj)).trans hκ)) hδ.2
  exact ⟨I, b, hδI, fun j hj => hΦ' _ ⟨hface, hb j (hA j hj)⟩⟩

omit [Fintype ι] in
/-- Over the cell of `σ` the projection of a boundary cone of `σ` containing `τ` lies in the
exchanged star. -/
theorem ConeComplex.Cobordism.map_mem_side (hσ : σ ∈ (B.fan c₀).cones)
    {γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    (hγ : γ ∈ fanBoundaryCones (Fan.ofCone (B.fan c₀).lattice ((B.fan c₀).isToricCone hσ)) (0, z))
    (hτγ : τ ≤ γ.map (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ)) :
    K.faceLE c₀ c₀ ∧ ∃ (h : K.rays c₀ ⊆ K.rays c₀) (s : (B.fan c₀).cones),
      (∀ x ∈ s.1, ∀ j : K.rays c₀, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
      s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
      ∃ γ' ∈ fanBoundaryCones
          (Fan.ofCone (B.fan c₀).lattice ((B.fan c₀).isToricCone s.2)) (0, z),
        (K.faceLE c₀ c₀ ∧ ∃ (h : K.rays c₀ ⊆ K.rays c₀) (t : PointedCone ℝ (K.rays c₀ → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c₀, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧
            t ≤ γ'.map (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ)) ∧
        ∃ a ∈ (B.fan c₀).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c₀).cones ∧
          γ.map (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ) =
            γ'.map (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ) ⊔
              a.map (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ) := by
  have hrefl := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.1 c₀
  refine ⟨hrefl, subset_rfl, ⟨σ, hσ⟩, fun _ _ j hj => absurd j.2 hj, ?_, γ, hγ,
    ⟨hrefl, subset_rfl, τ, fun _ _ j hj => absurd j.2 hj, ?_, hτγ⟩, ⊥, ?_, bot_inf_eq _, ?_, ?_⟩
  · exact Submodule.map_id σ
  · exact Submodule.map_id τ
  · refine (B.fan c₀).mem_of_isFaceOf hσ ?_
    exact PointedCone.bot_isFaceOf_iff.2 ((B.fan c₀).isToricCone hσ).salient
  · rwa [bot_sup_eq]
  · exact (by rw [show (⊥ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)).map
        (LinearMap.fst ℝ (K.rays c₀ → ℝ) ℝ) = ⊥ from Submodule.map_bot _, sup_bot_eq])

omit [Fintype ι] in
/-- A cone spanned by a subfamily of independent vectors spanning a cone of a fan is a cone of the
fan. -/
theorem hull_image_mem_cones_of_omit {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} {x : ι → V} {j₀ : ι}
    (hli : LinearIndependent ℝ fun k : {k // k ≠ j₀} => x k)
    (hmem : PointedCone.hull ℝ (x '' {k | k ≠ j₀}) ∈ Φ.cones) {S : Set ι} (hS : j₀ ∉ S) :
    PointedCone.hull ℝ (x '' S) ∈ Φ.cones := by
  refine Φ.mem_of_isFaceOf hmem ?_
  have h1 := PointedCone.isFaceOf_hull_image hli
    (C := PointedCone.hull ℝ (x '' {k | k ≠ j₀})) (by rw [Set.image_eq_range]; rfl)
    {k | k.1 ∈ S}
  have h2 : (fun k : {k // k ≠ j₀} => x k) '' {k | k.1 ∈ S} = x '' S := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, fun h => hS (h ▸ hk)⟩, hk, rfl⟩
  rwa [h2] at h1

end HodgeAtoms

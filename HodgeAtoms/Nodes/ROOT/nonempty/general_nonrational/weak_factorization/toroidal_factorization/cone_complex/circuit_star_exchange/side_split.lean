module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.omitted_faces
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Copies of a cone of a cobordism in a larger cell

Let `σ` be a cone of a cobordism over a cell `c₀`, spanned by independent vectors `g j`, and `c` a
cell with `c₀` as a face. A cone of the exchanged star of the copy of `σ` over `c` in one vertical
direction is spanned by projected generators and a projected link cone `a`; replacing its part in
`σ` by a facet omitting a generator with positive coefficient gives a cone of the exchanged star in
the opposite direction.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c₀ c : K.Cell}

/-- A cone contains a copy of `τ` exactly when it contains the extension by zero of `τ`. -/
theorem ConeComplex.contains_copy_iff (h : K.rays c₀ ⊆ K.rays c) (hface : K.faceLE c₀ c)
    {τ : PointedCone ℝ (K.rays c₀ → ℝ)} {δ : PointedCone ℝ (K.rays c → ℝ)} :
    (K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
      (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
      t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ) ↔
      τ.map (ConeComplex.faceExtend h) ≤ δ := by
  constructor
  · rintro ⟨-, h', t, ht, rfl, hle⟩
    rwa [ConeComplex.map_faceExtend_restrict h' ht]
  · intro hle
    refine ⟨hface, h, _, ?_, ?_, hle⟩
    · rintro _ ⟨y, -, rfl⟩ j hj
      exact ConeComplex.faceExtend_apply_eq_zero h y hj
    · ext y
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        change LinearMap.funLeft ℝ ℝ (Set.inclusion h) (ConeComplex.faceExtend h y') ∈ τ
        rwa [ConeComplex.funLeft_faceExtend]
      · intro hy
        exact ⟨_, ⟨y, hy, rfl⟩, ConeComplex.funLeft_faceExtend h y⟩

variable {ι : Type*} [Fintype ι] {g : ι → (K.rays c₀ → ℝ) × ℝ} {ρ : ι → ℝ} {z : ℝ}
  {σ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}

omit [Fintype ι] in
/-- The copy over a larger cell of the cone spanned by the `g j`. -/
theorem ConeComplex.copy_eq_hull (h : K.rays c₀ ⊆ K.rays c)
    (hσ : σ = PointedCone.hull ℝ (Set.range g)) {s : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hs : ∀ x ∈ s, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0)
    (hsσ : s.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ) :
    s = PointedCone.hull ℝ (Set.range fun j => (ConeComplex.faceExtend h (g j).1, (g j).2)) := by
  have h1 : s = σ.map ((ConeComplex.faceExtend h).prodMap LinearMap.id) := by
    subst hsσ
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, Prod.ext (ConeComplex.faceExtend_funLeft h (hs y hy)) rfl⟩
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      have h2 : ((ConeComplex.faceExtend h).prodMap LinearMap.id)
          (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) y') = y' :=
        Prod.ext (ConeComplex.faceExtend_funLeft h (hs y' hy')) rfl
      change ((ConeComplex.faceExtend h).prodMap LinearMap.id)
          (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) y') ∈ s
      rwa [h2]
  rw [h1, hσ, ← Set.image_univ, map_hull_image, Set.image_univ]
  rfl

omit [Fintype ι] in
/-- The copies of independent vectors are independent. -/
theorem ConeComplex.linearIndependent_copy (h : K.rays c₀ ⊆ K.rays c)
    (hg : LinearIndependent ℝ g) :
    LinearIndependent ℝ fun j => (ConeComplex.faceExtend h (g j).1, (g j).2) := by
  refine LinearIndependent.of_comp
    ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap (LinearMap.id (R := ℝ) (M := ℝ))) ?_
  convert hg using 1
  funext j
  exact Prod.ext (ConeComplex.funLeft_faceExtend h _) rfl

/-- A cone of the exchanged star in the direction `(0, z) = ∑ ρ j • g j` is spanned by projected
generators and a projected link cone; with a facet omitting a generator with positive coefficient
it gives a cone of the exchanged star in the direction `(0, -z)`. -/
theorem ConeComplex.Cobordism.side_split (h : K.rays c₀ ⊆ K.rays c)
    (hg : LinearIndependent ℝ g) (hσ : σ = PointedCone.hull ℝ (Set.range g))
    (hu : ((0 : K.rays c₀ → ℝ), z) = ∑ j, ρ j • g j)
    {P P' : PointedCone ℝ (K.rays c → ℝ) → Prop}
    (hP' : ∀ κ, PointedCone.hull ℝ
      ((fun j => ConeComplex.faceExtend h (g j).1) '' {j | ρ j < 0}) ≤ κ → P' κ)
    {δ : PointedCone ℝ (K.rays c → ℝ)}
    (hδ : ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
      (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
      s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
      ∃ γ ∈ fanBoundaryCones (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, z),
        P (γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
        ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
          δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
            a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) :
    ∃ (I : Set ι) (b : PointedCone ℝ (K.rays c → ℝ)),
      δ = PointedCone.hull ℝ ((fun j => ConeComplex.faceExtend h (g j).1) '' I) ⊔ b ∧
      ∀ j, 0 < ρ j → ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
        (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
        s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ ∧
        ∃ γ ∈ fanBoundaryCones
            (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, -z),
          P' (γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
          ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
            PointedCone.hull ℝ
                ((fun j => ConeComplex.faceExtend h (g j).1) '' {k | k ≠ j}) ⊔ b =
              γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
                a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
  obtain ⟨h', s, hsv, hsσ, γ, hγ, -, a, ha, has, has', rfl⟩ := hδ
  have hs := ConeComplex.copy_eq_hull h hσ hsv hsσ
  have hG := ConeComplex.linearIndependent_copy h hg
  set G : ι → (K.rays c → ℝ) × ℝ := fun j => (ConeComplex.faceExtend h (g j).1, (g j).2)
    with hG_def
  have huG : ((0 : K.rays c → ℝ), z) = ∑ j, ρ j • G j := by
    have h1 := congrArg ((ConeComplex.faceExtend h).prodMap (LinearMap.id (R := ℝ) (M := ℝ))) hu
    rw [map_sum] at h1
    refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun j _ => ?_))
    · exact Prod.ext (map_zero (ConeComplex.faceExtend h)).symm rfl
    · rw [map_smul]
      rfl
  have huG' : ((0 : K.rays c → ℝ), -z) = ∑ j, (-ρ j) • G j := by
    simp only [neg_smul, Finset.sum_neg_distrib, ← huG]
    exact Prod.ext neg_zero.symm rfl
  have hγs := ((mem_fanBoundaryCones_ofCone_iff _ _ hG hs huG).1 hγ).1
  have hγI := PointedCone.Face.eq_hull_image (⟨γ, hγs⟩ : (s.1).Face) hs
  change γ = _ at hγI
  have hmap : ∀ S : Set ι, (PointedCone.hull ℝ (G '' S)).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
      PointedCone.hull ℝ ((fun j => ConeComplex.faceExtend h (g j).1) '' S) := fun S =>
    map_hull_image _ S
  refine ⟨{j | G j ∈ γ}, a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ), ?_, fun j hj => ?_⟩
  · rw [← hmap]
    exact congrArg (fun κ => κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔ _) hγI
  · refine ⟨h, s, hsv, hsσ, PointedCone.hull ℝ (G '' {k | k ≠ j}), ?_, ?_, a, ha, has, has', ?_⟩
    · refine (mem_fanBoundaryCones_ofCone_iff _ _ hG hs huG').2
        ⟨PointedCone.isFaceOf_hull_image hG hs _, j, by linarith, gen_notMem_hull_omit hG j⟩
    · rw [hmap]
      refine hP' _ (Submodule.span_mono (Set.image_mono fun k hk => ?_))
      rintro rfl
      exact absurd hj (not_lt.2 (le_of_lt hk))
    · rw [hmap]

end HodgeAtoms

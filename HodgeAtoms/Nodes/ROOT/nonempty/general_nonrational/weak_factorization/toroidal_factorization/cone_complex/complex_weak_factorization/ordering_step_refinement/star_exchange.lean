module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement.star_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement.star_near
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The exchange at the closed star of a cone of a cobordism

Let `s` be a cone of a cobordism with independent generators `gen j`, and let
`(0, z) = ∑ ρ j • gen j` with all `ρ j ≠ 0`. Let `Δ` be a fan in the orthant containing the
projections of the boundary cones of the closed star of `s` in the direction `(0, z)`. The cones of
`Δ` containing the projections of all `gen j` with `0 < ρ j` are exactly the projected boundary
cones with that property, and these are sums of a projected face of `s` and a projected link cone.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric Filter Topology ConeComplex.Cobordism

universe u

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c : K.Cell} {z z' : ℝ}
  {s κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} {ι : Type*} [Fintype ι]
  {gen : ι → (K.rays c → ℝ) × ℝ} {ρ ρ' : ι → ℝ}
  {Ψ : Fan (K.heightLattice c)} {Δ Δ' : Fan (K.cellLattice c)}

omit [Fintype ι] in
/-- The projection of the cone spanned by some generators lies in `δ` exactly when `δ` contains
their projections. -/
theorem map_fst_hull_le_iff {δ : PointedCone ℝ (K.rays c → ℝ)} {A : Set ι} :
    (PointedCone.hull ℝ (gen '' A)).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ≤ δ ↔
      ∀ j ∈ A, (gen j).1 ∈ δ := by
  constructor
  · intro h j hj
    exact h ⟨gen j, Submodule.subset_span ⟨j, hj, rfl⟩, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 : PointedCone.hull ℝ (gen '' A) ≤
        δ.comap (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      exact h j hj
    exact h1 hx

/-- A cone of `Δ` containing the projections of the generators with positive coefficient is the
projection of a boundary cone of the closed star. -/
private theorem exists_boundary_cone_of_gen_mem (hz : z = 1 ∨ z = -1) (hs : s ∈ (B.fan c).cones)
    (hg : LinearIndependent ℝ gen) (hsg : s = PointedCone.hull ℝ (Set.range gen))
    (hu : ((0 : K.rays c → ℝ), z) = ∑ j, ρ j • gen j) (hρ : ∀ j, ρ j ≠ 0)
    (hneg : ∃ j, ρ j < 0)
    (hΨ : ∀ κ, κ ∈ Ψ.cones ↔ ∃ Γ ∈ (B.fan c).cones, s.IsFaceOf Γ ∧ κ.IsFaceOf Γ)
    (hpos : ∀ δ ∈ Δ.cones, ∀ x ∈ δ, 0 ≤ x)
    (hΔ : ∀ κ ∈ fanBoundaryCones Ψ (0, z), κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ Δ.cones)
    {δ : PointedCone ℝ (K.rays c → ℝ)} (hδ : δ ∈ Δ.cones)
    (ht : ∀ j, 0 < ρ j → (gen j).1 ∈ δ) :
    ∃ κ ∈ fanBoundaryCones Ψ (0, z), κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = δ := by
  have hsimp := B.isSimplicial c
  have hgs : ∀ j, gen j ∈ s := fun j => hsg.ge (Submodule.subset_span ⟨j, rfl⟩)
  have hsum : ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j • gen j ∈ s := fun a ha =>
    Submodule.sum_mem _ fun j _ => s.smul_mem (ha j) (hgs j)
  have hsupp : ∀ x ∈ s, x ∈ (B.fan c).support := fun x hx => (Fan.mem_support _).2 ⟨s, hs, hx⟩
  set b : (K.rays c → ℝ) × ℝ := ∑ j, |ρ j| • gen j with hb
  have hbs : b ∈ s := hsum _ fun j => abs_nonneg _
  have hbrel : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf s → τ ≠ s → b ∉ τ := by
    intro τ hτ hne hbτ
    have h1 := (coeff_of_mem_face hg hsg hτ hbτ).2
    refine hne (le_antisymm hτ.le ?_)
    rw [hsg]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact h1 j (abs_ne_zero.2 (hρ j))
  have h1 : b + (1 : ℝ) • ((0 : K.rays c → ℝ), z) ∈ (B.fan c).support := by
    refine hsupp _ ?_
    have : b + (1 : ℝ) • ((0 : K.rays c → ℝ), z) = ∑ j, (|ρ j| + ρ j) • gen j := by
      rw [one_smul, hu, hb, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (add_smul _ _ _).symm
    rw [this]
    exact hsum _ fun j => by linarith [neg_abs_le (ρ j)]
  have h2 : b + (1 : ℝ) • ((0 : K.rays c → ℝ), -z) ∈ (B.fan c).support := by
    refine hsupp _ ?_
    have h3 : ((0 : K.rays c → ℝ), -z) = -((0 : K.rays c → ℝ), z) := by ext <;> simp
    have : b + (1 : ℝ) • ((0 : K.rays c → ℝ), -z) = ∑ j, (|ρ j| - ρ j) • gen j := by
      rw [one_smul, h3, hu, hb, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [this]
    exact hsum _ fun j => by linarith [le_abs_self (ρ j)]
  have hbδ : b.1 ∈ δ := by
    have h3 : b = ∑ j, (2 * max (ρ j) 0) • gen j - ((0 : K.rays c → ℝ), z) := by
      rw [hu, hb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul]
      congr 1
      rcases le_total 0 (ρ j) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    have h4 : b.1 = ∑ j, (2 * max (ρ j) 0) • (gen j).1 := by
      rw [h3]; simp [Prod.fst_sum]
    rw [h4]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge 0 (ρ j) with h | h
    · exact δ.smul_mem (by positivity : (0 : ℝ) ≤ 2 * max (ρ j) 0) (ht j h)
    · rw [max_eq_right h]; simp
  obtain ⟨d, hd, hdrel⟩ := exists_isRelInt_of_fg (Δ.isToricCone hδ).fg
  obtain ⟨η, hη, hsη, ε, hε, hbη⟩ :=
    exists_star_point hz hs hbs hbrel h1 h2 (hpos δ hδ d hd)
  obtain ⟨κ, hκη, ⟨j, hj, hjκ⟩, t, hκt⟩ :=
    exists_boundary_point (hsimp η hη) hg hsg hsη hu hneg hbη
  have hmem : ∀ κ', κ'.IsFaceOf κ → κ' ∈ fanBoundaryCones Ψ (0, z) := fun κ' hκ' =>
    (mem_star_boundary_iff hsimp hg hsg hΨ hu).2
      ⟨(hΨ κ').2 ⟨η, hη, hsη, hκ'.trans hκη⟩, j, hj, fun h => hjκ (hκ'.le h)⟩
  have hpt : b.1 + ε • d ∈ κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :=
    ⟨_, hκt, by simp⟩
  have hrel : ∀ τ : PointedCone ℝ (K.rays c → ℝ), τ.IsFaceOf δ → τ ≠ δ → b.1 + ε • d ∉ τ := by
    intro τ hτ hne h
    rw [add_comm] at h
    exact hdrel τ hτ hne (hτ.2 hd hbδ hε h)
  have hface : δ.IsFaceOf (κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) :=
    isFaceOf_of_isRelInt_mem hδ (hΔ κ (hmem κ (PointedCone.IsFaceOf.refl κ)))
      (δ.add_mem hbδ (δ.smul_mem hε.le hd)) hrel hpt
  have hκ' : (κ ⊓ δ.comap (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf κ := by
    refine ⟨inf_le_left, ?_⟩
    rintro x y a hx hy ha ⟨-, h⟩
    refine ⟨hx, hface.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha ?_⟩
    simpa using h
  refine ⟨_, hmem _ hκ', le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hface.le hx
    exact ⟨y, ⟨hy, hx⟩, rfl⟩

/-- The cones of `Δ` containing the projections of the generators with positive coefficient are the
sums of the projection of a boundary face of `s` with that property and a projected link cone. -/
theorem star_side_eq (hz : z = 1 ∨ z = -1) (hs : s ∈ (B.fan c).cones)
    (hg : LinearIndependent ℝ gen) (hsg : s = PointedCone.hull ℝ (Set.range gen))
    (hu : ((0 : K.rays c → ℝ), z) = ∑ j, ρ j • gen j) (hρ : ∀ j, ρ j ≠ 0)
    (hneg : ∃ j, ρ j < 0)
    (hΨ : ∀ κ, κ ∈ Ψ.cones ↔ ∃ Γ ∈ (B.fan c).cones, s.IsFaceOf Γ ∧ κ.IsFaceOf Γ)
    (hpos : ∀ δ ∈ Δ.cones, ∀ x ∈ δ, 0 ≤ x)
    (hΔ : ∀ κ ∈ fanBoundaryCones Ψ (0, z), κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ Δ.cones)
    {δ : PointedCone ℝ (K.rays c → ℝ)} :
    (δ ∈ Δ.cones ∧ ∀ j, 0 < ρ j → (gen j).1 ∈ δ) ↔
      ∃ γ ∈ fanBoundaryCones (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone hs)) (0, z),
        (∀ j, 0 < ρ j → (gen j).1 ∈ γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ∧
        ∃ a ∈ (B.fan c).cones, a ⊓ s = ⊥ ∧ a ⊔ s ∈ (B.fan c).cones ∧
          δ = γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔
            a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
  have hsimp := B.isSimplicial c
  have hzz : z * z = 1 := by rcases hz with rfl | rfl <;> norm_num
  have hs0 : ∀ κ, κ ∈ (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone hs)).cones ↔
      κ.IsFaceOf s := fun κ => Fan.mem_ofCone_cones _ _
  have hbd : ∀ γ, γ ∈ fanBoundaryCones
      (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone hs)) (0, z) ↔
      γ.IsFaceOf s ∧ ∃ j, ρ j < 0 ∧ gen j ∉ γ := by
    intro γ
    rw [mem_star_boundary_iff (Φ := Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone hs))
      (fun κ hκ => hsimp κ ((B.fan c).mem_of_isFaceOf hs ((hs0 κ).1 hκ))) hg hsg ?_ hu, hs0]
    intro κ
    rw [hs0]
    constructor
    · intro h
      exact ⟨s, (hs0 s).2 (PointedCone.IsFaceOf.refl s), PointedCone.IsFaceOf.refl s, h⟩
    · rintro ⟨Γ, hΓ, -, h⟩
      exact h.trans ((hs0 Γ).1 hΓ)
  constructor
  · rintro ⟨hδ, ht⟩
    obtain ⟨κ, hκ, rfl⟩ :=
      exists_boundary_cone_of_gen_mem hz hs hg hsg hu hρ hneg hΨ hpos hΔ hδ ht
    obtain ⟨hκΨ, j, hj, hjκ⟩ := (mem_star_boundary_iff hsimp hg hsg hΨ hu).1 hκ
    obtain ⟨Γ, hΓ, hsΓ, hκΓ⟩ := (hΨ κ).1 hκΨ
    obtain ⟨a, ha, has, has', hκa⟩ :=
      exists_link_decomposition hΓ (hsimp Γ hΓ) hg hsg hsΓ hκΓ
    have hγ : (κ ⊓ s).IsFaceOf s := by
      refine ⟨inf_le_right, ?_⟩
      rintro x y e hx hy he ⟨h, -⟩
      exact ⟨hκΓ.2 (hsΓ.le hx) (hsΓ.le hy) he h, hx⟩
    refine ⟨κ ⊓ s, (hbd _).2 ⟨hγ, j, hj, fun h => hjκ h.1⟩, fun j₀ hj₀ => ?_, a, ha, has, has', ?_⟩
    · refine ⟨gen j₀, ⟨?_, hsg.ge (Submodule.subset_span ⟨j₀, rfl⟩)⟩, rfl⟩
      refine gen_mem_of_map_mem (hsimp Γ hΓ) hg hsg hsΓ hκΓ hu
        (π := LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ?_ ⟨j, hj, hjκ⟩ hj₀ (ht j₀ hj₀)
      intro x y hxy
      have hxy : x.1 = y.1 := hxy
      refine ⟨(x.2 - y.2) * z, Prod.ext (by simp [hxy]) ?_⟩
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (y.2 - x.2) * hzz
    · exact (congrArg (PointedCone.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) hκa).trans
        (Submodule.map_sup _ _ _)
  · rintro ⟨γ, hγ, ht, a, ha, has, has', rfl⟩
    obtain ⟨hγs, j, hj, hjγ⟩ := (hbd γ).1 hγ
    obtain ⟨h1, h2, h3⟩ := sup_link_mem hsimp hs hg hsg hγs ha has has'
    have h4 : γ ⊔ a ∈ fanBoundaryCones Ψ (0, z) :=
      (mem_star_boundary_iff hsimp hg hsg hΨ hu).2
        ⟨(hΨ _).2 ⟨a ⊔ s, has', h1, h2⟩, j, hj, fun h => hjγ ((h3 j).1 h)⟩
    refine ⟨?_, fun j₀ hj₀ => Submodule.mem_sup_left (ht j₀ hj₀)⟩
    have h5 : (γ ⊔ a).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
        γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊔ a.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :=
      Submodule.map_sup _ _ _
    rw [← h5]
    exact hΔ _ h4

/-- One half of the comparison away from the star: a cone of `Δ` not containing all projected
generators with positive coefficient is a cone of `Δ'` not containing all projected generators with
negative coefficient. -/
theorem star_compl_mem (hs : s ∈ (B.fan c).cones)
    (hg : LinearIndependent ℝ gen) (hsg : s = PointedCone.hull ℝ (Set.range gen))
    (hu : ((0 : K.rays c → ℝ), z) = ∑ j, ρ j • gen j)
    (hu' : ((0 : K.rays c → ℝ), z') = ∑ j, ρ' j • gen j) (hρ' : ∀ j, ρ' j = -ρ j)
    (hneg : ∃ j, ρ j < 0)
    (hΨ : ∀ κ, κ ∈ Ψ.cones ↔ ∃ Γ ∈ (B.fan c).cones, s.IsFaceOf Γ ∧ κ.IsFaceOf Γ)
    (hΔ : ∀ κ ∈ fanBoundaryCones Ψ (0, z), κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ Δ.cones)
    (hΔ' : ∀ κ ∈ fanBoundaryCones Ψ (0, z'),
      κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ Δ'.cones)
    (hstep : ∀ δ ∈ Δ.cones, (¬ ∃ κ ∈ fanBoundaryCones Ψ (0, z),
      κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = δ) → δ ∈ Δ'.cones)
    {δ : PointedCone ℝ (K.rays c → ℝ)} (hδ : δ ∈ Δ.cones)
    (ht : ¬ ∀ j, 0 < ρ j → (gen j).1 ∈ δ) :
    δ ∈ Δ'.cones ∧ ¬ ∀ j, 0 < ρ' j → (gen j).1 ∈ δ := by
  classical
  have hsimp := B.isSimplicial c
  constructor
  · by_cases h : ∃ κ ∈ fanBoundaryCones Ψ (0, z),
        κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = δ
    · obtain ⟨κ, hκ, rfl⟩ := h
      push Not at ht
      obtain ⟨j, hj, hjκ⟩ := ht
      have hκΨ := ((mem_star_boundary_iff hsimp hg hsg hΨ hu).1 hκ).1
      refine hΔ' κ ((mem_star_boundary_iff hsimp hg hsg hΨ hu').2
        ⟨hκΨ, j, by rw [hρ']; linarith, fun h => hjκ ⟨gen j, h, rfl⟩⟩)
    · exact hstep δ hδ h
  · intro h'
    refine ht ?_
    -- the common point of the two projected half-cones
    have hm : ∑ j, max (ρ j) 0 • (gen j).1 = ∑ j, max (ρ' j) 0 • (gen j).1 := by
      have h1 : ∑ j, ρ j • (gen j).1 = 0 := by
        have h2 := congrArg Prod.fst hu
        simpa [Prod.fst_sum] using h2.symm
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, hρ', max_zero_sub_max_neg_zero_eq_self]
    have hmδ : ∑ j, max (ρ j) 0 • (gen j).1 ∈ δ := by
      rw [hm]
      refine Submodule.sum_mem _ fun j _ => ?_
      rcases lt_or_ge 0 (ρ' j) with h | h
      · exact δ.smul_mem (le_max_right _ _) (h' j h)
      · rw [max_eq_right h]; simp
    set A : Set ι := {j | 0 < ρ j} with hA
    obtain ⟨j₁, hj₁⟩ := hneg
    have hface : (PointedCone.hull ℝ (gen '' A)).IsFaceOf s :=
      PointedCone.isFaceOf_hull_image hg hsg _
    have hbd : PointedCone.hull ℝ (gen '' A) ∈ fanBoundaryCones Ψ (0, z) := by
      refine (mem_star_boundary_iff hsimp hg hsg hΨ hu).2
        ⟨(hΨ _).2 ⟨s, hs, PointedCone.IsFaceOf.refl s, hface⟩, j₁, hj₁, fun h => ?_⟩
      have h1 : 0 < ρ j₁ := (PointedCone.apply_mem_hull_image_iff hg).1 h
      linarith
    set t : PointedCone ℝ (K.rays c → ℝ) :=
      (PointedCone.hull ℝ (gen '' A)).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) with ht'
    have hgt : ∀ j ∈ A, (gen j).1 ∈ t := map_fst_hull_le_iff.1 le_rfl
    have hterm : ∀ j, max (ρ j) 0 • (gen j).1 ∈ t := by
      intro j
      rcases lt_or_ge 0 (ρ j) with h | h
      · exact t.smul_mem (le_max_right _ _) (hgt j h)
      · rw [max_eq_right h]; simp
    have hmt : ∑ j, max (ρ j) 0 • (gen j).1 ∈ t := Submodule.sum_mem _ fun j _ => hterm j
    have hrel : ∀ τ : PointedCone ℝ (K.rays c → ℝ), τ.IsFaceOf t → τ ≠ t →
        ∑ j, max (ρ j) 0 • (gen j).1 ∉ τ := by
      intro τ hτ hne h
      refine hne (le_antisymm hτ.le (map_fst_hull_le_iff.2 fun j hj => ?_))
      have hj : 0 < ρ j := hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
      exact hτ.2 (hgt j hj) (Submodule.sum_mem _ fun i _ => hterm i) (lt_max_of_lt_left hj) h
    have h1 := isFaceOf_of_isRelInt_mem (hΔ _ hbd) hδ hmt hrel hmδ
    exact fun j hj => h1.le (hgt j hj)

end HodgeAtoms

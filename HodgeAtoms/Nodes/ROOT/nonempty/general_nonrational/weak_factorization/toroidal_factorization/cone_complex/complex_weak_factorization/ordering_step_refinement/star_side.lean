module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_helpers
public import Mathlib.Geometry.Convex.Cone.Simplicial
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The boundary of the closed star of a simplicial cone in a fan

Let `s` be a cone of a simplicial fan with independent generators `gen j`, and `u = ∑ r j • gen j`.
A cone of the closed star of `s` is a boundary cone of the star in the direction `u` exactly when
it omits a generator `gen j` with `r j < 0`.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric Filter Topology

variable {N V W ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] [Fintype ι]
  {i : N →+ V} {Φ Ψ : Fan i} {s Γ κ : PointedCone ℝ V} {gen : ι → V} {r : ι → ℝ} {u : V}

/-- From a point of a cone in no proper face, one can move a little away from every point of the
cone. -/
theorem exists_sub_smul_mem {F : PointedCone ℝ V} {p y : V} (hp : p ∈ F)
    (hrel : ∀ τ : PointedCone ℝ V, τ.IsFaceOf F → τ ≠ F → p ∉ τ) (hy : y ∈ F) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ θ → p - t • y ∈ F := by
  let G : PointedCone ℝ V :=
    { carrier := {v | v ∈ F ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ θ → p - t • v ∈ F}
      zero_mem' := ⟨F.zero_mem, 1, one_pos, fun t _ _ => by simpa using hp⟩
      add_mem' := by
        rintro v w ⟨hv, a, ha, hav⟩ ⟨hw, b, hb, hbw⟩
        refine ⟨F.add_mem hv hw, min a b / 2, half_pos (lt_min ha hb), fun t h0 h1 => ?_⟩
        have h2 := hav (2 * t) (by linarith) (by linarith [min_le_left a b])
        have h3 := hbw (2 * t) (by linarith) (by linarith [min_le_right a b])
        have h4 : p - t • (v + w) =
            (1 / 2 : ℝ) • (p - (2 * t) • v) + (1 / 2 : ℝ) • (p - (2 * t) • w) := by module
        rw [h4]
        exact F.add_mem (F.smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) h2)
          (F.smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) h3)
      smul_mem' := by
        rintro ⟨c, hc⟩ v ⟨hv, a, ha, hav⟩
        refine ⟨F.smul_mem hc hv, a / (c + 1), by positivity, fun t h0 h1 => ?_⟩
        have h2 : t * (c + 1) ≤ a := (le_div_iff₀ (by positivity)).1 h1
        have h3 := hav (t * c) (by positivity) (by nlinarith)
        rw [mul_smul] at h3
        exact h3 }
  have hG : G.IsFaceOf F := by
    refine ⟨fun v hv => hv.1, ?_⟩
    rintro x z a hx hz ha ⟨-, θ, hθ, hxz⟩
    refine ⟨hx, θ * a, by positivity, fun t h0 h1 => ?_⟩
    have h2 := hxz (t / a) (by positivity) ((div_le_iff₀ ha).2 h1)
    have h3 : p - t • x = (p - (t / a) • (a • x + z)) + (t / a) • z := by
      have : t = t / a * a := by field_simp
      rw [smul_add, smul_smul, ← this]; abel
    rw [h3]
    exact F.add_mem h2 (F.smul_mem (by positivity : (0 : ℝ) ≤ t / a) hz)
  have hpG : p ∈ G := by
    refine ⟨hp, 1, one_pos, fun t h0 h1 => ?_⟩
    have h2 : p - t • p = (1 - t) • p := by module
    rw [h2]
    exact F.smul_mem (by linarith : (0 : ℝ) ≤ 1 - t) hp
  have hGF : G = F := by
    by_contra hne
    exact hrel G hG hne hpG
  exact (hGF.ge hy).2

/-- The coefficients of a point of a face of a simplicial cone. -/
theorem coeff_of_mem_face {A : Type*} [Fintype A] {G : A → V} (hG : LinearIndependent ℝ G)
    (hΓ : Γ = PointedCone.hull ℝ (Set.range G)) (hκ : κ.IsFaceOf Γ) {c : A → ℝ}
    (h : ∑ a, c a • G a ∈ κ) : (∀ a, 0 ≤ c a) ∧ ∀ a, c a ≠ 0 → G a ∈ κ := by
  have h1 : κ = PointedCone.hull ℝ (G '' {a | G a ∈ κ}) :=
    PointedCone.Face.eq_hull_image ⟨κ, hκ⟩ hΓ
  have h2 := h1.le h
  obtain ⟨c', hc', hc0, hcs⟩ := PointedCone.mem_hull_image_iff_sum.1 h2
  have h3 : c' = c := by
    apply hG.fintypeLinearCombination_injective
    simpa [Fintype.linearCombination_apply] using hcs
  subst h3
  exact ⟨hc0, fun a ha => by_contra fun hn => ha (hc' a hn)⟩

omit [Fintype ι] in
/-- The generators of a face of a simplicial cone are part of a family of generators of the cone. -/
private theorem exists_extend_generators (hΓ : Γ.IsSimplicial) (hg : LinearIndependent ℝ gen)
    (hs : s = PointedCone.hull ℝ (Set.range gen)) (hsΓ : s.IsFaceOf Γ) :
    ∃ (m : ℕ) (G : ι ⊕ Fin m → V), LinearIndependent ℝ G ∧
      Γ = PointedCone.hull ℝ (Set.range G) ∧ ∀ j, G (.inl j) = gen j := by
  classical
  obtain ⟨S, hSf, hSli, hSΓ⟩ := hΓ
  have : Finite S := hSf
  let v : S → V := Subtype.val
  have hv : LinearIndependent ℝ v := hSli
  have hΓv : Γ = PointedCone.hull ℝ (Set.range v) := by rw [← hSΓ, Subtype.range_coe]
  have hs' : s = PointedCone.hull ℝ (v '' {j | v j ∈ s}) :=
    PointedCone.Face.eq_hull_image ⟨s, hsΓ⟩ hΓv
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {j : S // v j ∉ s}
  have hspan : ∀ A : Set V, ∀ x ∈ PointedCone.hull ℝ A, x ∈ Submodule.span ℝ A := by
    intro A x hx
    have : PointedCone.hull ℝ A ≤ (Submodule.span ℝ A).restrictScalars {c : ℝ // 0 ≤ c} :=
      Submodule.span_le.2 Submodule.subset_span
    exact this hx
  have hrg : Set.range (fun k => v (e.symm k).1) = v '' {j | v j ∉ s} := by
    ext x; constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, (e.symm k).2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨e ⟨j, hj⟩, by simp⟩
  refine ⟨m, Sum.elim gen fun k => v (e.symm k).1, ?_, ?_, fun j => rfl⟩
  · refine hg.sum_type (hv.comp _ (Subtype.val_injective.comp e.symm.injective)) ?_
    have h1 : Submodule.span ℝ (Set.range gen) ≤ Submodule.span ℝ (v '' {j | v j ∈ s}) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact hspan _ _ (hs'.le (hs.ge (Submodule.subset_span ⟨j, rfl⟩)))
    have h2 : Disjoint (Submodule.span ℝ (v '' {j | v j ∈ s}))
        (Submodule.span ℝ (v '' {j | v j ∉ s})) :=
      hv.disjoint_span_image (Set.disjoint_left.2 fun j h h' => h' h)
    rw [hrg]
    exact h2.mono_left h1
  · rw [Set.Sum.elim_range, hrg]
    apply le_antisymm
    · rw [hΓv]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      by_cases hj : v j ∈ s
      · exact Submodule.span_mono Set.subset_union_left (hs.le hj)
      · exact Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ (⟨j, rfl⟩ | ⟨j, -, rfl⟩)
      · exact hsΓ.le (hs.ge (Submodule.subset_span ⟨j, rfl⟩))
      · exact hΓv.ge (Submodule.subset_span ⟨j, rfl⟩)

/-- A combination of the generators of a face, written with all generators. -/
private theorem sum_elim_smul {m : ℕ} {G : ι ⊕ Fin m → V} (hGg : ∀ j, G (.inl j) = gen j) (r : ι → ℝ) :
    ∑ a, (Sum.elim r fun _ => 0 : ι ⊕ Fin m → ℝ) a • G a = ∑ j, r j • gen j := by
  simp [Fintype.sum_sum_type, hGg]

/-- A cone of the closed star of `s` is a boundary cone of the star in the direction
`u = ∑ r j • gen j` exactly when it omits a generator with negative coefficient. -/
theorem mem_star_boundary_iff (hΦ : ∀ κ ∈ Φ.cones, κ.IsSimplicial)
    (hg : LinearIndependent ℝ gen) (hs : s = PointedCone.hull ℝ (Set.range gen))
    (hΨ : ∀ κ, κ ∈ Ψ.cones ↔ ∃ Γ ∈ Φ.cones, s.IsFaceOf Γ ∧ κ.IsFaceOf Γ)
    (hu : u = ∑ j, r j • gen j) :
    κ ∈ fanBoundaryCones Ψ u ↔ κ ∈ Ψ.cones ∧ ∃ j, r j < 0 ∧ gen j ∉ κ := by
  have hgs : ∀ j, gen j ∈ s := fun j => hs.ge (Submodule.subset_span ⟨j, rfl⟩)
  have hsum : ∀ c : ι → ℝ, (∀ j, 0 ≤ c j) → ∑ j, c j • gen j ∈ s := fun c hc =>
    Submodule.sum_mem _ fun j _ => s.smul_mem (hc j) (hgs j)
  have hsplit : u + ∑ j, max (-r j) 0 • gen j = ∑ j, max (r j) 0 • gen j := by
    rw [hu, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    have := max_zero_sub_max_neg_zero_eq_self (r j)
    linarith
  constructor
  · intro h
    obtain ⟨hκ, p, hp, hrel, hev⟩ := mem_fanBoundaryCones.1 h
    refine ⟨hκ, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨Γ, hΓ, hsΓ, hκΓ⟩ := (hΨ κ).1 hκ
    have hy : ∑ j, max (-r j) 0 • gen j ∈ κ := by
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : r j < 0
      · exact κ.smul_mem (le_max_right (-r j) 0) (hcon j hj)
      · rw [max_eq_right (by linarith), zero_smul]; exact κ.zero_mem
    obtain ⟨θ, hθ, hmem⟩ := exists_sub_smul_mem hp hrel hy
    have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ θ :=
      nhdsWithin_le_nhds (Iic_mem_nhds hθ)
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
    have hε : (0 : ℝ) < ε := h3
    apply h1
    refine (Fan.mem_support _).2 ⟨Γ, (hΨ Γ).2 ⟨Γ, hΓ, hsΓ, .refl _⟩, ?_⟩
    have h4 : p + ε • u = (p - ε • ∑ j, max (-r j) 0 • gen j) +
        ε • ∑ j, max (r j) 0 • gen j := by
      rw [← hsplit, smul_add]; abel
    rw [h4]
    exact Γ.add_mem (hκΓ.le (hmem ε hε.le h2))
      (Γ.smul_mem hε.le
        (hsΓ.le (hsum _ fun j => le_max_right _ _)))
  · rintro ⟨hκ, j₀, hj₀, hj₀κ⟩
    obtain ⟨Γ, hΓ, hsΓ, hκΓ⟩ := (hΨ κ).1 hκ
    obtain ⟨m, G, hG, hΓG, hGg⟩ := exists_extend_generators (hΦ Γ hΓ) hg hs hsΓ
    obtain ⟨p, hp, hrel⟩ :=
      ConeComplex.Cobordism.exists_isRelInt_of_fg (Ψ.isToricCone hκ).fg
    refine mem_fanBoundaryCones.2 ⟨hκ, p, hp, hrel, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε hx
    have hε : (0 : ℝ) < ε := hε
    obtain ⟨κ', hκ', hxκ'⟩ := (Fan.mem_support _).1 hx
    obtain ⟨Γ', hΓ', hsΓ', hκΓ'⟩ := (hΨ κ').1 hκ'
    have hxΓ' : p + ε • u ∈ Γ' := hκΓ'.le hxκ'
    have hsm : ∀ c : ι → ℝ, (∀ j, 0 ≤ c j) → ε • ∑ j, c j • gen j ∈ s := fun c hc =>
      s.smul_mem hε.le (hsum c hc)
    have h4 : p + ε • u + ε • ∑ j, max (-r j) 0 • gen j =
        p + ε • ∑ j, max (r j) 0 • gen j := by
      rw [← hsplit, smul_add]; abel
    have h5 : p + ε • u + ε • ∑ j, max (-r j) 0 • gen j ∈ Γ' ⊓ Γ := by
      refine ⟨Γ'.add_mem hxΓ' (hsΓ'.le (hsm _ fun j => le_max_right _ _)), ?_⟩
      rw [h4]
      exact Γ.add_mem (hκΓ.le hp) (hsΓ.le (hsm _ fun j => le_max_right _ _))
    have h6 : p + ε • u ∈ Γ := ((Φ.inf_isFaceOf_left hΓ' hΓ).mem_of_add_mem_left hxΓ'
      (hsΓ'.le (hsm _ fun j => le_max_right _ _)) h5).2
    have hpG : p ∈ PointedCone.hull ℝ (G '' Set.univ) := by
      rw [Set.image_univ, ← hΓG]; exact hκΓ.le hp
    obtain ⟨c, -, -, hcp⟩ := PointedCone.mem_hull_image_iff_sum.1 hpG
    have hc0 : c (.inl j₀) = 0 := by
      by_contra hne
      exact hj₀κ (hGg j₀ ▸ (coeff_of_mem_face hG hΓG hκΓ (hcp ▸ hp)).2 _ hne)
    have h7 : p + ε • u = ∑ a, (c a + ε * (Sum.elim r fun _ => 0 : ι ⊕ Fin m → ℝ) a) • G a := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [hcp, sum_elim_smul hGg, hu]
    have h8 := (coeff_of_mem_face hG hΓG (.refl _) (h7 ▸ h6)).1 (.inl j₀)
    simp only [Sum.elim_inl, hc0, zero_add] at h8
    nlinarith

/-- If a cone of the star omits a generator with negative coefficient and its projection along `u`
contains the projection of a generator with positive coefficient, it contains that generator. -/
theorem gen_mem_of_map_mem (hΓs : Γ.IsSimplicial) (hg : LinearIndependent ℝ gen)
    (hs : s = PointedCone.hull ℝ (Set.range gen)) (hsΓ : s.IsFaceOf Γ) (hκΓ : κ.IsFaceOf Γ)
    (hu : u = ∑ j, r j • gen j) {π : V →ₗ[ℝ] W}
    (hπ : ∀ x y, π x = π y → ∃ t : ℝ, x = y + t • u) (hj : ∃ j, r j < 0 ∧ gen j ∉ κ)
    {j₀ : ι} (hj₀ : 0 < r j₀) (h : π (gen j₀) ∈ κ.map π) : gen j₀ ∈ κ := by
  classical
  obtain ⟨m, G, hG, hΓG, hGg⟩ := exists_extend_generators hΓs hg hs hsΓ
  obtain ⟨y, hy, hyπ⟩ := PointedCone.mem_map.1 h
  obtain ⟨t, rfl⟩ := hπ y (gen j₀) hyπ
  by_contra hn
  obtain ⟨j₁, hj₁, hj₁κ⟩ := hj
  have h1 : gen j₀ + t • u = ∑ a, ((Pi.single (.inl j₀) 1 : ι ⊕ Fin m → ℝ) a +
      t * (Sum.elim r fun _ => 0 : ι ⊕ Fin m → ℝ) a) • G a := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [sum_elim_smul hGg, ← hu]
    simp [Pi.single_apply, ite_smul, hGg]
  obtain ⟨h2, h3⟩ := coeff_of_mem_face hG hΓG hκΓ (h1 ▸ hy)
  have h4 : 1 + t * r j₀ = 0 := by
    by_contra hne
    exact hn (hGg j₀ ▸ h3 (.inl j₀) (by simpa using hne))
  have h5 : j₁ ≠ j₀ := by rintro rfl; linarith
  have h6 : t * r j₁ = 0 := by
    by_contra hne
    exact hj₁κ (hGg j₁ ▸ h3 (.inl j₁) (by simpa [Pi.single_apply, h5] using hne))
  have h7 : t = 0 := (mul_eq_zero.1 h6).resolve_right hj₁.ne
  rw [h7] at h4
  norm_num at h4

/-- A cone of the closed star of `s` is the sum of its face in `s` and a cone of the link. -/
theorem exists_link_decomposition (hΓ : Γ ∈ Φ.cones) (hΓs : Γ.IsSimplicial)
    (hg : LinearIndependent ℝ gen) (hs : s = PointedCone.hull ℝ (Set.range gen))
    (hsΓ : s.IsFaceOf Γ) (hκΓ : κ.IsFaceOf Γ) :
    ∃ a ∈ Φ.cones, a ⊓ s = ⊥ ∧ a ⊔ s ∈ Φ.cones ∧ κ = (κ ⊓ s) ⊔ a := by
  obtain ⟨m, G, hG, hΓG, hGg⟩ := exists_extend_generators hΓs hg hs hsΓ
  have hface : ∀ A : Set (ι ⊕ Fin m), (PointedCone.hull ℝ (G '' A)).IsFaceOf Γ :=
    fun A => PointedCone.isFaceOf_hull_image hG hΓG A
  have hsG : s = PointedCone.hull ℝ (G '' Set.range Sum.inl) := by
    rw [hs, ← Set.range_comp]; congr 2; ext j; exact (hGg j).symm
  have hκG : κ = PointedCone.hull ℝ (G '' {a | G a ∈ κ}) :=
    PointedCone.Face.eq_hull_image ⟨κ, hκΓ⟩ hΓG
  refine ⟨PointedCone.hull ℝ (G '' {a | G a ∈ κ ∧ a ∉ Set.range Sum.inl}),
    Φ.mem_of_isFaceOf hΓ (hface _), ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨c, hc, -, hcx⟩ := PointedCone.mem_hull_image_iff_sum.1 hx1
    have h1 := (coeff_of_mem_face hG hΓG hsΓ (hcx ▸ hx2)).2
    have h2 : c = 0 := by
      funext a
      by_contra hne
      have h3 : G a ∈ PointedCone.hull ℝ (G '' Set.range Sum.inl) := hsG ▸ h1 a hne
      exact hne (hc a fun h => h.2 ((PointedCone.apply_mem_hull_image_iff hG).1 h3))
    simp [← hcx, h2]
  · rw [hsG]
    have : PointedCone.hull ℝ (G '' {a | G a ∈ κ ∧ a ∉ Set.range Sum.inl}) ⊔
        PointedCone.hull ℝ (G '' Set.range Sum.inl) =
        PointedCone.hull ℝ (G '' ({a | G a ∈ κ ∧ a ∉ Set.range Sum.inl} ∪ Set.range Sum.inl)) := by
      rw [Set.image_union]; exact (Submodule.span_union _ _).symm
    rw [this]
    exact Φ.mem_of_isFaceOf hΓ (hface _)
  · apply le_antisymm
    · refine hκG.le.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨a, ha, rfl⟩
      by_cases h : a ∈ Set.range (Sum.inl : ι → ι ⊕ Fin m)
      · refine Submodule.mem_sup_left ⟨ha, ?_⟩
        rw [hsG]; exact Submodule.subset_span ⟨a, h, rfl⟩
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, ⟨ha, h⟩, rfl⟩)
    · refine sup_le inf_le_left (Submodule.span_le.2 ?_)
      rintro _ ⟨a, ha, rfl⟩
      exact ha.1

/-- The sum of a face of `s` and a cone of the link is a cone of the closed star, with the same
generators of `s`. -/
theorem sup_link_mem (hΦ : ∀ κ ∈ Φ.cones, κ.IsSimplicial) (hsΦ : s ∈ Φ.cones)
    (hg : LinearIndependent ℝ gen) (hs : s = PointedCone.hull ℝ (Set.range gen))
    {γ a : PointedCone ℝ V} (hγ : γ.IsFaceOf s) (ha : a ∈ Φ.cones) (has : a ⊓ s = ⊥)
    (has' : a ⊔ s ∈ Φ.cones) :
    s.IsFaceOf (a ⊔ s) ∧ (γ ⊔ a).IsFaceOf (a ⊔ s) ∧ ∀ j, gen j ∈ γ ⊔ a ↔ gen j ∈ γ := by
  have hsΓ : s.IsFaceOf (a ⊔ s) := Φ.isFaceOf_of_le has' hsΦ le_sup_right
  have haΓ : a.IsFaceOf (a ⊔ s) := Φ.isFaceOf_of_le has' ha le_sup_left
  obtain ⟨m, G, hG, hΓG, hGg⟩ := exists_extend_generators (hΦ _ has') hg hs hsΓ
  have hγG : γ = PointedCone.hull ℝ (G '' {b | G b ∈ γ}) :=
    PointedCone.Face.eq_hull_image ⟨γ, hγ.trans hsΓ⟩ hΓG
  have haG : a = PointedCone.hull ℝ (G '' {b | G b ∈ a}) :=
    PointedCone.Face.eq_hull_image ⟨a, haΓ⟩ hΓG
  have hsup : γ ⊔ a = PointedCone.hull ℝ (G '' ({b | G b ∈ γ} ∪ {b | G b ∈ a})) := by
    rw [Set.image_union]
    exact (congrArg₂ (· ⊔ ·) hγG haG).trans (Submodule.span_union _ _).symm
  refine ⟨hsΓ, hsup ▸ PointedCone.isFaceOf_hull_image hG hΓG _, fun j => ⟨fun h => ?_,
    fun h => Submodule.mem_sup_left h⟩⟩
  rw [hsup, ← hGg j, PointedCone.apply_mem_hull_image_iff hG] at h
  rcases h with h | h
  · exact hGg j ▸ h
  · exfalso
    have h1 : gen j ∈ a ⊓ s := ⟨hGg j ▸ h, hs.ge (Submodule.subset_span ⟨j, rfl⟩)⟩
    rw [has] at h1
    exact hg.ne_zero j ((Submodule.mem_bot _).1 h1)

/-- Moving a point of a cone of the star along `u` until it leaves the cone gives a point of a face
which omits a generator with negative coefficient. -/
theorem exists_boundary_point (hΓs : Γ.IsSimplicial) (hg : LinearIndependent ℝ gen)
    (hs : s = PointedCone.hull ℝ (Set.range gen)) (hsΓ : s.IsFaceOf Γ)
    (hu : u = ∑ j, r j • gen j) (hneg : ∃ j, r j < 0) {x : V} (hx : x ∈ Γ) :
    ∃ κ : PointedCone ℝ V, κ.IsFaceOf Γ ∧ (∃ j, r j < 0 ∧ gen j ∉ κ) ∧ ∃ t : ℝ, x + t • u ∈ κ := by
  classical
  obtain ⟨m, G, hG, hΓG, hGg⟩ := exists_extend_generators hΓs hg hs hsΓ
  have hxG : x ∈ PointedCone.hull ℝ (G '' Set.univ) := by rwa [Set.image_univ, ← hΓG]
  obtain ⟨c, -, hc0, hcx⟩ := PointedCone.mem_hull_image_iff_sum.1 hxG
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun j => r j < 0).exists_min_image
    (fun j => c (.inl j) / -r j) (by obtain ⟨j, hj⟩ := hneg; exact ⟨j, by simp [hj]⟩)
  have hr0 : r j₀ < 0 := by simpa using hj₀
  set t : ℝ := c (.inl j₀) / -r j₀ with ht
  have ht0 : 0 ≤ t := div_nonneg (hc0 _) (by linarith)
  let d : ι ⊕ Fin m → ℝ := fun a => c a + t * (Sum.elim r fun _ => 0 : ι ⊕ Fin m → ℝ) a
  have hd : x + t • u = ∑ a, d a • G a := by
    simp only [d, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hcx, sum_elim_smul hGg, hu]
  have hd0 : ∀ a, 0 ≤ d a := by
    rintro (j | b)
    · by_cases hj : r j < 0
      · have h1 := hmin j (by simp [hj])
        have h2 : t * -r j ≤ c (.inl j) := (le_div_iff₀ (by linarith)).1 h1
        simp only [d, Sum.elim_inl]; linarith
      · have : 0 ≤ t * r j := mul_nonneg ht0 (not_lt.1 hj)
        simp only [d, Sum.elim_inl]; linarith [hc0 (.inl j)]
    · simpa [d] using hc0 (.inr b)
  refine ⟨PointedCone.hull ℝ (G '' {a | d a ≠ 0}), PointedCone.isFaceOf_hull_image hG hΓG _,
    ⟨j₀, hr0, ?_⟩, t, ?_⟩
  · rw [← hGg j₀, PointedCone.apply_mem_hull_image_iff hG]
    simp only [Set.mem_ofPred_eq, not_not, d, Sum.elim_inl]
    rw [ht, div_neg, neg_mul, div_mul_cancel₀ _ hr0.ne, add_neg_cancel]
  · rw [hd]
    exact PointedCone.mem_hull_image_iff_sum.2 ⟨d, fun a ha => by simpa using ha, hd0, rfl⟩

/-- If a fan with closed cones contains points `q + ε • w` for arbitrarily small `ε > 0`, one of
its cones contains `q` and such points. -/
theorem exists_cone_mem_near [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (T : Set (PointedCone ℝ V)) (hT : T.Finite) (hcl : ∀ κ ∈ T, IsClosed (κ : Set V)) {q w : V}
    (h : ∃ᶠ ε : ℝ in 𝓝[>] 0, ∃ κ ∈ T, q + ε • w ∈ κ) :
    ∃ κ ∈ T, q ∈ κ ∧ ∃ᶠ ε : ℝ in 𝓝[>] 0, q + ε • w ∈ κ := by
  have h1 : ∃ κ ∈ T, ∃ᶠ ε : ℝ in 𝓝[>] 0, q + ε • w ∈ κ := by
    by_contra hcon
    push Not at hcon
    refine h ?_
    have h2 := (Filter.eventually_all_finite hT).2 hcon
    filter_upwards [h2] with ε hε
    rintro ⟨κ, hκ, hm⟩
    exact hε κ hκ hm
  obtain ⟨κ, hκ, hf⟩ := h1
  refine ⟨κ, hκ, ?_, hf⟩
  have ht : Tendsto (fun ε : ℝ => q + ε • w) (𝓝[>] 0) (𝓝 q) := by
    have : Continuous fun ε : ℝ => q + ε • w := by fun_prop
    have h3 := this.tendsto 0
    simp only [zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  exact (hcl κ hκ).mem_of_frequently_of_tendsto hf ht

end HodgeAtoms

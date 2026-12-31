module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.star_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Existence of smooth star subdivisions of a cone complex

Let `Δ` be a subdivision of a regular cone complex with regular fans, `c₀` a cell and `τ ≠ 0` a
cone of the fan of `c₀` meeting the interior of the orthant. Star subdividing the fan of every
cell `c ≥ c₀` along the copy of `τ` (its extension by zero), and leaving the other fans unchanged,
gives a subdivision again.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

variable {K : ConeComplex.{u}} {Δ : K.Subdivision}

/-- Extension by zero from `b` to `d` and then to `c` is extension by zero from `b` to `c`. -/
theorem ConeComplex.faceExtend_faceExtend {b d c : K.Cell} (hbd : K.rays b ⊆ K.rays d)
    (hdc : K.rays d ⊆ K.rays c) (hbc : K.rays b ⊆ K.rays c) (v : K.rays b → ℝ) :
    ConeComplex.faceExtend hdc (ConeComplex.faceExtend hbd v) = ConeComplex.faceExtend hbc v := by
  classical
  funext r
  rw [ConeComplex.faceExtend_apply, ConeComplex.faceExtend_apply]
  by_cases hb : r.1 ∈ K.rays b
  · rw [dite_eq_left (hbd hb), dite_eq_left hb, ConeComplex.faceExtend_apply, dite_eq_left hb]
  · rw [dite_eq_right hb]
    by_cases hd : r.1 ∈ K.rays d
    · rw [dite_eq_left hd, ConeComplex.faceExtend_apply, dite_eq_right hb]
    · rw [dite_eq_right hd]

/-- An extension by zero vanishes at the new rays. -/
theorem ConeComplex.faceExtend_apply_eq_zero {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (v : K.rays d → ℝ) {r : K.rays c} (hr : r.1 ∉ K.rays d) : ConeComplex.faceExtend h v r = 0 := by
  rw [ConeComplex.faceExtend_apply, dite_eq_right hr]

/-- The vectors of a cone of a cell fan which vanish outside the rays of a face form a face of the
cone. -/
theorem ConeComplex.Subdivision.exists_isFaceOf_vanishing {c : K.Cell} (d : K.Cell)
    {σ : PointedCone ℝ (K.rays c → ℝ)} (hσ : σ ∈ (Δ.fan c).cones) :
    ∃ F : PointedCone ℝ (K.rays c → ℝ), F.IsFaceOf σ ∧
      ∀ v, v ∈ F ↔ v ∈ σ ∧ ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0 := by
  have hnn : ∀ v ∈ σ, ∀ r, 0 ≤ v r := by
    intro v hv
    have h1 : v ∈ (Δ.fan c).support := (Δ.fan c).subset_support hσ hv
    rw [Δ.support_eq c] at h1
    exact Pi.le_def.1 ((PointedCone.mem_positive ℝ (K.rays c → ℝ)).1 h1)
  let F : PointedCone ℝ (K.rays c → ℝ) :=
    { carrier := {v | v ∈ σ ∧ ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0}
      add_mem' := fun ha hb => ⟨σ.add_mem ha.1 hb.1, fun r hr => by
        rw [Pi.add_apply, ha.2 r hr, hb.2 r hr, add_zero]⟩
      zero_mem' := ⟨σ.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun a _ hb => ⟨σ.smul_mem a.2 hb.1, fun r hr => by
        rw [Pi.smul_apply, hb.2 r hr, smul_zero]⟩ }
  refine ⟨F, ⟨fun v hv => hv.1, ?_⟩, fun v => Iff.rfl⟩
  intro x y a hx hy ha hxy
  refine ⟨hx, fun r hr => ?_⟩
  have h1 : a * x r + y r = 0 := hxy.2 r hr
  have h2 := hnn x hx r
  have h3 := hnn y hy r
  have h4 : a * x r = 0 := le_antisymm (by linarith) (mul_nonneg ha.le h2)
  exact (mul_eq_zero.1 h4).resolve_left ha.ne'

/-- The copy in the fan of a larger cell of a cone of the fan of a face: a cone lies in the fan of
the face exactly when its extension by zero lies in the larger fan. -/
theorem ConeComplex.Subdivision.map_faceExtend_mem_iff {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hface : K.faceLE d c) {C : PointedCone ℝ (K.rays d → ℝ)} :
    C.map (ConeComplex.faceExtend h) ∈ (Δ.fan c).cones ↔ C ∈ (Δ.fan d).cones := by
  refine ⟨fun hC => ?_, fun hC => Δ.map_faceExtend_mem_fan h hface hC⟩
  rw [Δ.face_compat c d h hface]
  refine ⟨_, ⟨hC, ?_⟩, ?_⟩
  · rintro _ ⟨v, -, rfl⟩ r hr
    exact ConeComplex.faceExtend_apply_eq_zero h v hr
  · ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have h1 := ConeComplex.funLeft_faceExtend h v
      exact h1.symm ▸ hv
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, ConeComplex.funLeft_faceExtend h x⟩

/-- Extension by zero preserves and reflects inclusions of cones. -/
theorem ConeComplex.map_faceExtend_le_iff {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    {C D : PointedCone ℝ (K.rays d → ℝ)} :
    C.map (ConeComplex.faceExtend h) ≤ D.map (ConeComplex.faceExtend h) ↔ C ≤ D := by
  constructor
  · intro hle x hx
    obtain ⟨y, hy, hyx⟩ := hle ⟨x, hx, rfl⟩
    exact ConeComplex.faceExtend_injective h hyx ▸ hy
  · rintro hle _ ⟨x, hx, rfl⟩
    exact ⟨x, hle hx, rfl⟩

/-- The sum of the primitive generators of a cone extends by zero to the sum of the primitive
generators of the extended cone. -/
theorem ConeComplex.Subdivision.sum_primitiveGenerator_faceExtend {d c : K.Cell}
    (h : K.rays d ⊆ K.rays c) (hface : K.faceLE d c) {σ : PointedCone ℝ (K.rays d → ℝ)}
    (hσ : σ ∈ (Δ.fan d).cones) {σ' : PointedCone ℝ (K.rays c → ℝ)} (hσ' : σ' ∈ (Δ.fan c).cones)
    (hσσ' : σ' = σ.map (ConeComplex.faceExtend h)) {w : K.rays d → ℤ} {w' : K.rays c → ℤ}
    (hw : w = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) ((Δ.fan d).isToricCone hσ).fg,
      primitiveGenerator (Δ.fan d).lattice ((Δ.fan d).isToricCone hσ) ρ)
    (hw' : w' = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ')
      ((Δ.fan c).isToricCone hσ').fg,
      primitiveGenerator (Δ.fan c).lattice ((Δ.fan c).isToricCone hσ') ρ) :
    K.cellLattice c w' = ConeComplex.faceExtend h (K.cellLattice d w) := by
  classical
  subst hσσ'
  rw [hw, hw', map_sum, map_sum, map_sum]
  have hbij := mapRayOfInjective_bijective (ConeComplex.faceExtend_injective h)
    ((Δ.fan d).isToricCone hσ).salient ((Δ.fan c).isToricCone hσ').salient
  symm
  refine Finset.sum_bij
    (fun ρ _ => mapRayOfInjective (ConeComplex.faceExtend_injective h) ρ) ?_ ?_ ?_ ?_
  · intro ρ _
    exact (ToricRay.mem_faceFinset _ _).2
      (mapRayOfInjective (ConeComplex.faceExtend_injective h) ρ).val.isFaceOf.le
  · intro ρ _ ρ' _ hρ
    exact hbij.1 hρ
  · intro ρ _
    obtain ⟨ρ', hρ'⟩ := hbij.2 ρ
    exact ⟨ρ', (ToricRay.mem_faceFinset _ _).2 ρ'.val.isFaceOf.le, hρ'⟩
  · intro ρ _
    exact (Δ.primitiveGenerator_faceExtend h hface hσ ρ).symm

/-- Extension by zero of a cone with one more generator. -/
theorem ConeComplex.map_faceExtend_sup_hull {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (γ : PointedCone ℝ (K.rays d → ℝ)) (x : K.rays d → ℝ) :
    (γ ⊔ PointedCone.hull ℝ {x}).map (ConeComplex.faceExtend h) =
      γ.map (ConeComplex.faceExtend h) ⊔ PointedCone.hull ℝ {ConeComplex.faceExtend h x} := by
  have h1 : (γ ⊔ PointedCone.hull ℝ {x}).map (ConeComplex.faceExtend h) =
      γ.map (ConeComplex.faceExtend h) ⊔
        (PointedCone.hull ℝ {x}).map (ConeComplex.faceExtend h) := Submodule.map_sup _ _ _
  have h2 : (PointedCone.hull ℝ {x}).map (ConeComplex.faceExtend h) =
      PointedCone.hull ℝ (ConeComplex.faceExtend h '' {x}) := Submodule.map_span _ _
  rw [h1, h2, Set.image_singleton]

/-- Star subdivisions along a cone of the fan of a face and along its extension by zero have the
same cones on that face. -/
theorem ConeComplex.Subdivision.map_faceExtend_mem_starSubdivisionAlong_iff
    (hΔ : ∀ c, (Δ.fan c).IsRegular) {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hface : K.faceLE d c) {σ : PointedCone ℝ (K.rays d → ℝ)} (hσ : σ ∈ (Δ.fan d).cones)
    {σ' : PointedCone ℝ (K.rays c → ℝ)} (hσ' : σ' ∈ (Δ.fan c).cones)
    (hσσ' : σ' = σ.map (ConeComplex.faceExtend h)) {C : PointedCone ℝ (K.rays d → ℝ)} :
    C.map (ConeComplex.faceExtend h) ∈ ((Δ.fan c).starSubdivisionAlong (hΔ c) hσ').cones ↔
      C ∈ ((Δ.fan d).starSubdivisionAlong (hΔ d) hσ).cones := by
  classical
  have hww := Δ.sum_primitiveGenerator_faceExtend h hface hσ hσ' hσσ' rfl rfl
  rw [mem_starSubdivisionAlong_iff (hΔ c) hσ' rfl, mem_starSubdivisionAlong_iff (hΔ d) hσ rfl, hww]
  generalize K.cellLattice d _ = x
  constructor
  · rintro (⟨hC, hle⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, hC⟩)
    · refine Or.inl ⟨(Δ.map_faceExtend_mem_iff h hface).1 hC, fun hle' => hle ?_⟩
      rw [hσσ']
      exact (ConeComplex.map_faceExtend_le_iff h).2 hle'
    · obtain ⟨F, hF, hFmem⟩ := Δ.exists_isFaceOf_vanishing d hτ
      have hFc : F ∈ (Δ.fan c).cones := (Δ.fan c).mem_of_isFaceOf hτ hF
      have hγF : γ ≤ F := fun v hv => (hFmem v).2 ⟨hγ.le hv, fun r hr => by
        have h1 : v ∈ C.map (ConeComplex.faceExtend h) := by
          rw [hC]
          exact Submodule.mem_sup_left hv
        obtain ⟨u, -, rfl⟩ := h1
        exact ConeComplex.faceExtend_apply_eq_zero h u hr⟩
      have hσF : σ' ≤ F := fun v hv => (hFmem v).2 ⟨hστ hv, fun r hr => by
        rw [hσσ'] at hv
        obtain ⟨u, -, rfl⟩ := hv
        exact ConeComplex.faceExtend_apply_eq_zero h u hr⟩
      have hFe := ConeComplex.map_faceExtend_restrict h (σ := F) fun v hv => ((hFmem v).1 hv).2
      have hγe := ConeComplex.map_faceExtend_restrict h (σ := γ)
        fun v hv => ((hFmem v).1 (hγF hv)).2
      generalize F.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = F₀ at hFe
      generalize γ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = γ₀ at hγe
      subst hFe hγe hσσ'
      have hF₀ := (Δ.map_faceExtend_mem_iff h hface).1 hFc
      have hγ₀ := (Δ.map_faceExtend_mem_iff h hface).1 ((Δ.fan c).mem_of_isFaceOf hτ hγ)
      refine Or.inr ⟨F₀, hF₀, (ConeComplex.map_faceExtend_le_iff h).1 hσF, γ₀,
        (Δ.fan d).isFaceOf_of_le hF₀ hγ₀ ((ConeComplex.map_faceExtend_le_iff h).1 hγF),
        fun hle => hσγ ((ConeComplex.map_faceExtend_le_iff h).2 hle), ?_⟩
      rw [← ConeComplex.map_faceExtend_sup_hull] at hC
      exact le_antisymm ((ConeComplex.map_faceExtend_le_iff h).1 hC.le)
        ((ConeComplex.map_faceExtend_le_iff h).1 hC.ge)
  · subst hσσ'
    rintro (⟨hC, hle⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩)
    · exact Or.inl ⟨(Δ.map_faceExtend_mem_iff h hface).2 hC,
        fun hle' => hle ((ConeComplex.map_faceExtend_le_iff h).1 hle')⟩
    · refine Or.inr ⟨_, (Δ.map_faceExtend_mem_iff h hface).2 hτ,
        (ConeComplex.map_faceExtend_le_iff h).2 hστ, γ.map (ConeComplex.faceExtend h), ?_,
        fun hle => hσγ ((ConeComplex.map_faceExtend_le_iff h).1 hle),
        ConeComplex.map_faceExtend_sup_hull h γ x⟩
      exact (Δ.fan c).isFaceOf_of_le ((Δ.map_faceExtend_mem_iff h hface).2 hτ)
        ((Δ.map_faceExtend_mem_iff h hface).2 ((Δ.fan d).mem_of_isFaceOf hτ hγ))
        ((ConeComplex.map_faceExtend_le_iff h).2 hγ.le)

/-- Star subdividing along a cone not supported on a face leaves the cones on that face
unchanged. -/
theorem ConeComplex.Subdivision.map_faceExtend_mem_starSubdivisionAlong_iff_of_not_vanishing
    (hΔ : ∀ c, (Δ.fan c).IsRegular) {d c : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hface : K.faceLE d c) {σ' : PointedCone ℝ (K.rays c → ℝ)} (hσ' : σ' ∈ (Δ.fan c).cones)
    (hσ'd : ¬ ∀ v ∈ σ', ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0)
    {C : PointedCone ℝ (K.rays d → ℝ)} :
    C.map (ConeComplex.faceExtend h) ∈ ((Δ.fan c).starSubdivisionAlong (hΔ c) hσ').cones ↔
      C ∈ (Δ.fan d).cones := by
  classical
  obtain ⟨hw1, hw2, -⟩ := sum_primitiveGenerator_mem hσ' rfl
  rw [mem_starSubdivisionAlong_iff (hΔ c) hσ' rfl]
  constructor
  · rintro (⟨hC, -⟩ | ⟨τ, hτ, hστ, γ, hγ, hσγ, hC⟩)
    · exact (Δ.map_faceExtend_mem_iff h hface).1 hC
    · refine absurd ?_ hσ'd
      obtain ⟨F, hF, hFmem⟩ := Δ.exists_isFaceOf_vanishing d hσ'
      have h1 := hw2 F hF ((hFmem _).2 ⟨hw1, fun r hr => by
        have h2 : K.cellLattice c _ ∈ C.map (ConeComplex.faceExtend h) :=
          hC ▸ Submodule.mem_sup_right (PointedCone.subset_hull rfl)
        obtain ⟨u, -, hu⟩ := h2
        rw [← hu]
        exact ConeComplex.faceExtend_apply_eq_zero h u hr⟩)
      exact fun v hv => ((hFmem v).1 (h1 hv)).2
  · intro hC
    refine Or.inl ⟨(Δ.map_faceExtend_mem_iff h hface).2 hC, fun hle => hσ'd ?_⟩
    intro v hv r hr
    obtain ⟨u, -, rfl⟩ := hle hv
    exact ConeComplex.faceExtend_apply_eq_zero h u hr

/-- A smooth star subdivision at a chosen cone exists, and its fans are regular. -/
theorem ConeComplex.Subdivision.exists_isSmoothStarSubdivisionAt
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
    (hτ : τ ∈ (Δ.fan c₀).cones) (hτne : τ ≠ ⊥) (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r) :
    ∃ Δ' : K.Subdivision, (∀ c, (Δ'.fan c).IsRegular) ∧
      Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos := by
  classical
  obtain ⟨-, -, -, htrans, -, hmono, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hmem : ∀ c (hc : K.faceLE c₀ c),
      τ.map (ConeComplex.faceExtend (hmono _ _ hc)) ∈ (Δ.fan c).cones :=
    fun c hc => Δ.map_faceExtend_mem_fan _ hc hτ
  have hne : ∀ c (hc : K.faceLE c₀ c), τ.map (ConeComplex.faceExtend (hmono _ _ hc)) ≠ ⊥ := by
    intro c hc h0
    refine hτne ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h1 : ConeComplex.faceExtend (hmono _ _ hc) x ∈
        τ.map (ConeComplex.faceExtend (hmono _ _ hc)) := ⟨x, hx, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    exact ConeComplex.faceExtend_injective _ (h1.trans (map_zero _).symm)
  let F : ∀ c : K.Cell, Fan (K.cellLattice c) := fun c =>
    if hc : K.faceLE c₀ c then (Δ.fan c).starSubdivisionAlong (hΔ c) (hmem c hc) else Δ.fan c
  have hF1 : ∀ c (hc : K.faceLE c₀ c),
      F c = (Δ.fan c).starSubdivisionAlong (hΔ c) (hmem c hc) := fun c hc => dite_eq_left hc
  have hF2 : ∀ c, ¬ K.faceLE c₀ c → F c = Δ.fan c := fun c hc => dite_eq_right hc
  have hiff : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ C : PointedCone ℝ (K.rays d → ℝ),
        C.map (ConeComplex.faceExtend h) ∈ (F c).cones ↔ C ∈ (F d).cones := by
    intro c d h hdc C
    by_cases hc : K.faceLE c₀ c
    · rw [hF1 c hc]
      by_cases hd : K.faceLE c₀ d
      · rw [hF1 d hd]
        refine Δ.map_faceExtend_mem_starSubdivisionAlong_iff hΔ h hdc (hmem d hd) (hmem c hc) ?_
        ext x
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨_, ⟨v, hv, rfl⟩, ConeComplex.faceExtend_faceExtend _ _ _ v⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨v, hv, (ConeComplex.faceExtend_faceExtend _ _ _ v).symm⟩
      · rw [hF2 d hd]
        refine Δ.map_faceExtend_mem_starSubdivisionAlong_iff_of_not_vanishing hΔ h hdc
          (hmem c hc) fun hv => hd ?_
        refine PreConeComplex.faceLE_of_common hc hdc fun r hr => ?_
        by_contra hrd
        obtain ⟨v, hvτ, hvpos⟩ := hτpos
        have h1 := hv _ ⟨v, hvτ, rfl⟩ ⟨r, hmono _ _ hc hr⟩ hrd
        have h2 : ConeComplex.faceExtend (hmono _ _ hc) v ⟨r, hmono _ _ hc hr⟩ = v ⟨r, hr⟩ := by
          rw [ConeComplex.faceExtend_apply, dite_eq_left hr]
        exact (hvpos ⟨r, hr⟩).ne' (h2.symm.trans h1)
    · have hd : ¬ K.faceLE c₀ d := fun hd => hc (htrans _ _ _ hd hdc)
      rw [hF2 c hc, hF2 d hd]
      exact Δ.map_faceExtend_mem_iff h hdc
  refine ⟨⟨F, fun c => ?_, fun c d h hdc => ?_⟩, fun c => ?_, ?_⟩
  · by_cases hc : K.faceLE c₀ c
    · rw [hF1 c hc, Fan.support_starSubdivisionAlong _ _ _ (hne c hc)]
      exact Δ.support_eq c
    · rw [hF2 c hc]
      exact Δ.support_eq c
  · ext C
    constructor
    · intro hC
      refine ⟨_, ⟨(hiff c d h hdc C).2 hC, ?_⟩, ?_⟩
      · rintro _ ⟨v, -, rfl⟩ r hr
        exact ConeComplex.faceExtend_apply_eq_zero h v hr
      · ext x
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          have h1 := ConeComplex.funLeft_faceExtend h v
          exact h1.symm ▸ hv
        · intro hx
          exact ⟨_, ⟨x, hx, rfl⟩, ConeComplex.funLeft_faceExtend h x⟩
    · rintro ⟨D, ⟨hD, hDv⟩, rfl⟩
      refine (hiff c d h hdc _).1 ?_
      rw [ConeComplex.map_faceExtend_restrict h hDv]
      exact hD
  · change (F c).IsRegular
    by_cases hc : K.faceLE c₀ c
    · rw [hF1 c hc]
      exact Fan.isRegular_starSubdivisionAlong _ _ _
    · rw [hF2 c hc]
      exact hΔ c
  · refine (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ τ hτ hτne hτpos).2
      fun c => ⟨fun h hc σ hσ hσv hστ => ?_, fun hno => ?_⟩
    · have h1 : σ = τ.map (ConeComplex.faceExtend (hmono _ _ hc)) := by
        rw [← hστ]
        exact (ConeComplex.map_faceExtend_restrict h hσv).symm
      subst h1
      exact hF1 c hc
    · refine hF2 c fun hc => hno ⟨hmono _ _ hc, hc, _, hmem c hc, ?_, ?_⟩
      · rintro _ ⟨v, -, rfl⟩ r hr
        exact ConeComplex.faceExtend_apply_eq_zero _ v hr
      · ext x
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          have h1 := ConeComplex.funLeft_faceExtend (hmono _ _ hc) v
          exact h1.symm ▸ hv
        · intro hx
          exact ⟨_, ⟨x, hx, rfl⟩, ConeComplex.funLeft_faceExtend _ x⟩

end HodgeAtoms

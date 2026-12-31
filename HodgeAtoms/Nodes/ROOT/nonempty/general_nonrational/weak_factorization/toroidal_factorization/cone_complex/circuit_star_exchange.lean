module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.unit_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.omitted_faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.circuit_facets
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.exchange_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.common_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange.common_subdivision

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- The positive-height circuit relation indexes the lower facets by its positive
terms and the upper facets by its negative terms. A flip on the entire closed
star has a common smooth star refinement, including the case of a ray center.
The boundary used here is that of the face fan of the circuit itself. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange"]
theorem ConeComplex.Cobordism.circuit_star_exchange
    {K : ConeComplex.{u}} (B : K.Cobordism) (hB : B.IsPiNonsingular)
    (c₀ : K.Cell) (σ : (B.fan c₀).cones) (hσ : B.IsCircuit c₀ σ.1)
    (hmin : ∃ p ∈ σ.1, ∀ r, 0 < p.1 r) :
    let proj (c : K.Cell) := LinearMap.fst ℝ (K.rays c → ℝ) ℝ
    let faces (c : K.Cell) (s : (B.fan c).cones) :=
      Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)
    let boundary (z : ℝ) := fanBoundaryCones (faces c₀ σ) (0, z)
    let projected (z : ℝ) :=
      (fun γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) => γ.map (proj c₀)) '' boundary z
    ∃ (k l : ℕ) (ρ : Fin k ≃ ToricRay σ.1)
      (v : Fin k → (K.rays c₀ → ℤ)) (w : Fin k → ℝ),
      0 < l ∧ l < k ∧
      (∀ i, TauCeti.IsPrimitive (v i) ∧ (K.cellLattice c₀ (v i), w i) ∈ (ρ i).toPointedCone) ∧
      let r : Fin k → ℝ := fun i => if i.val < l then 1 else -1
      let m := ∑ i : Fin k, if i.val < l then v i else 0
      let lift := fun i => (K.cellLattice c₀ (v i), w i)
      let facet := fun i : Fin k => PointedCone.hull ℝ (lift '' {j | j ≠ i})
      let τm := (PointedCone.hull ℝ (lift '' {j | l ≤ j.val})).map (proj c₀)
      let τp := (PointedCone.hull ℝ (lift '' {j | j.val < l})).map (proj c₀)
      m = (∑ i : Fin k, if l ≤ i.val then v i else 0) ∧
      0 < ∑ i, r i * w i ∧
      (∀ a : Fin k → ℝ, (∑ i, a i • K.cellLattice c₀ (v i)) = 0 ↔
        ∃ t : ℝ, ∀ i, a i = t * r i) ∧
      (∀ γ, Maximal (fun δ => δ ∈ boundary (-1)) γ ↔ ∃ i : Fin k, i.val < l ∧ γ = facet i) ∧
      (∀ γ, Maximal (fun δ => δ ∈ boundary 1) γ ↔ ∃ i : Fin k, l ≤ i.val ∧ γ = facet i) ∧
      (∀ γ, Maximal (fun δ => δ ∈ projected (-1)) γ ↔
        ∃ i : Fin k, i.val < l ∧ γ = (facet i).map (proj c₀)) ∧
      (∀ γ, Maximal (fun δ => δ ∈ projected 1) γ ↔
        ∃ i : Fin k, l ≤ i.val ∧ γ = (facet i).map (proj c₀)) ∧
      (∀ i, IsRegularCone (K.cellLattice c₀) ((facet i).map (proj c₀)) ∧
        (if i.val < l then τm else τp) ≤ (facet i).map (proj c₀)) ∧
      TauCeti.IsPrimitive m ∧ K.cellLattice c₀ m ∈ τm ∧ K.cellLattice c₀ m ∈ τp ∧
      (∀ j, 0 < K.cellLattice c₀ m j) ∧
      (l = 1 → τp = PointedCone.hull ℝ {K.cellLattice c₀ m}) ∧
      (l = k - 1 → τm = PointedCone.hull ℝ {K.cellLattice c₀ m}) ∧
      let containsCopy (c : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
          (δ : PointedCone ℝ (K.rays c → ℝ)) : Prop :=
        K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ
      let side (c : K.Cell) (z : ℝ) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) :=
        {δ : PointedCone ℝ (K.rays c → ℝ) | K.faceLE c₀ c ∧
          ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
            (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
            s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = σ.1 ∧
            ∃ γ ∈ fanBoundaryCones (faces c s) (0, z),
              containsCopy c τ (γ.map (proj c)) ∧
              ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
                δ = γ.map (proj c) ⊔ a.map (proj c)}
      ∀ (Γ Γ' : K.Subdivision) (hΓ : ∀ c, (Γ.fan c).IsRegular)
        (hΓ' : ∀ c, (Γ'.fan c).IsRegular),
        (∀ c, {δ ∈ (Γ.fan c).cones | containsCopy c τm δ} = side c (-1) τm ∧
          {δ ∈ (Γ'.fan c).cones | containsCopy c τp δ} = side c 1 τp ∧
          {δ ∈ (Γ.fan c).cones | ¬ containsCopy c τm δ} =
            {δ ∈ (Γ'.fan c).cones | ¬ containsCopy c τp δ}) →
        ∃ (Γ'' : K.Subdivision) (hm : τm ∈ (Γ.fan c₀).cones) (hp : τp ∈ (Γ'.fan c₀).cones)
          (hm₀ : τm ≠ ⊥) (hp₀ : τp ≠ ⊥)
          (hmpos : ∃ x ∈ τm, ∀ j, 0 < x j) (hppos : ∃ x ∈ τp, ∀ j, 0 < x j),
          (∀ c, (Γ''.fan c).IsRegular) ∧
          Γ''.IsSmoothStarSubdivisionAt Γ hΓ c₀ τm hm hm₀ hmpos ∧
          Γ''.IsSmoothStarSubdivisionAt Γ' hΓ' c₀ τp hp hp₀ hppos ∧
          Γ''.IsSmoothStarSubdivision Γ hΓ ∧ Γ''.IsSmoothStarSubdivision Γ' hΓ' ∧
          PointedCone.hull ℝ {K.cellLattice c₀ m} ∈ (Γ''.fan c₀).cones ∧
          (l = 1 → Γ'' = Γ') ∧ (l = k - 1 → Γ'' = Γ) := by
  intro proj faces boundary projected
  obtain ⟨k, l, ρ, v, w, hl, hlk, hv, hli, hσg, hr, hh⟩ :=
    ConeComplex.Cobordism.exists_unit_relation hB hσ
  refine ⟨k, l, ρ, v, w, hl, hlk, hv, ?_⟩
  intro r m lift facet τm τp
  have hn : ∀ i, TauCeti.IsPrimitive (v i) := fun i => (hv i).1
  have hrp : ∀ i : Fin k, i.val < l → r i = 1 := fun i hi => ite_eq_left hi
  have hrn : ∀ i : Fin k, l ≤ i.val → r i = -1 := fun i hi => ite_eq_right hi.not_gt
  have hr0 : ∀ i, r i ≠ 0 := by
    intro i
    rcases lt_or_ge i.val l with hi | hi
    · rw [hrp i hi]
      exact one_ne_zero
    · rw [hrn i hi]
      exact neg_ne_zero.2 one_ne_zero
  have hSm : ∀ j : Fin k, (-1 : ℝ) * r j < 0 ↔ j ∈ {j : Fin k | j.val < l} := by
    intro j
    rcases lt_or_ge j.val l with hj | hj
    · rw [hrp j hj]
      exact iff_of_true (by norm_num) hj
    · rw [hrn j hj]
      exact iff_of_false (by norm_num) hj.not_gt
  have hSp : ∀ j : Fin k, (1 : ℝ) * r j < 0 ↔ j ∈ {j : Fin k | l ≤ j.val} := by
    intro j
    rcases lt_or_ge j.val l with hj | hj
    · rw [hrp j hj]
      exact iff_of_false (by norm_num) hj.not_ge
    · rw [hrn j hj]
      exact iff_of_true (by norm_num) hj
  obtain ⟨hm1, hm2⟩ := ConeComplex.Cobordism.maximal_boundary_iff σ.2 hli hσg hr hh hSm
    fun j hj j' hj' => (hrp j hj).trans (hrp j' hj').symm
  obtain ⟨hp1, hp2⟩ := ConeComplex.Cobordism.maximal_boundary_iff σ.2 hli hσg hr hh hSp
    fun j hj j' hj' => (hrn j hj).trans (hrn j' hj').symm
  let i₀ : Fin k := ⟨0, hl.trans hlk⟩
  let i₁ : Fin k := ⟨l, hlk⟩
  have hi₀ : i₀.val < l := hl
  have hi₁ : l ≤ i₁.val := le_rfl
  have hmeq : m = ∑ i : Fin k, if l ≤ i.val then v i else 0 :=
    (ConeComplex.side_sum_eq (fun i : Fin k => i.val < l) hr).trans
      (Finset.sum_congr rfl fun i _ => if_congr not_lt rfl rfl)
  have hτm : τm = PointedCone.hull ℝ
      ((fun j => K.cellLattice c₀ (v j)) '' {j : Fin k | l ≤ j.val}) := map_hull_image _ _
  have hτp : τp = PointedCone.hull ℝ
      ((fun j => K.cellLattice c₀ (v j)) '' {j : Fin k | j.val < l}) := map_hull_image _ _
  have hlem : ∀ i : Fin k, i.val < l → τm ≤ (facet i).map (proj c₀) := fun i hi =>
    Submodule.map_mono (Submodule.span_mono (Set.image_mono fun j hj hji =>
      (hji ▸ hi : j.val < l).not_ge hj))
  have hlep : ∀ i : Fin k, l ≤ i.val → τp ≤ (facet i).map (proj c₀) := fun i hi =>
    Submodule.map_mono (Submodule.span_mono (Set.image_mono fun j hj hji =>
      (hji ▸ hi : l ≤ j.val).not_gt hj))
  have hmprim : TauCeti.IsPrimitive m :=
    ConeComplex.Cobordism.isPrimitive_side_sum hB σ.2 hn hli hσg hr (hr0 i₁)
      (fun i : Fin k => i.val < l) hi₁.not_gt ⟨i₀, hi₀⟩
  have hmτm : K.cellLattice c₀ m ∈ τm := by
    rw [hτm, hmeq]
    exact ConeComplex.side_sum_mem fun i : Fin k => l ≤ i.val
  have hmτp : K.cellLattice c₀ m ∈ τp := by
    rw [hτp]
    exact ConeComplex.side_sum_mem fun i : Fin k => i.val < l
  have hmpos : ∀ j, 0 < K.cellLattice c₀ m j :=
    ConeComplex.Cobordism.side_sum_pos σ.2 hσg (fun i : Fin k => i.val < l) hr hmin
  have hl1 : l = 1 → τp = PointedCone.hull ℝ {K.cellLattice c₀ m} := fun h1 => by
    rw [hτp]
    exact hull_image_eq_of_unique (K.cellLattice c₀) v (fun i : Fin k => i.val < l) i₀
      fun j => ⟨fun hj => Fin.ext (show j.val = 0 by omega), fun hj => hj ▸ hi₀⟩
  have hlk1 : l = k - 1 → τm = PointedCone.hull ℝ {K.cellLattice c₀ m} := fun h1 => by
    rw [hτm, hmeq]
    exact hull_image_eq_of_unique (K.cellLattice c₀) v (fun i : Fin k => l ≤ i.val) i₁
      fun j => ⟨fun hj => Fin.ext (show j.val = l by have := j.2; omega), fun hj => hj ▸ hi₁⟩
  refine ⟨hmeq, hh, ConeComplex.relation_iff hli hr hh, hm1, hp1, hm2, hp2, fun i =>
    ⟨ConeComplex.Cobordism.isRegularCone_map_omit hB σ.2 hli hσg hr (hr0 i), ?_⟩, hmprim, hmτm,
    hmτp, hmpos, hl1, hlk1, ?_⟩
  · rcases lt_or_ge i.val l with hi | hi
    · rw [ite_eq_left hi]
      exact hlem i hi
    · rw [ite_eq_right hi.not_gt]
      exact hlep i hi
  intro containsCopy side Γ Γ' hΓ hΓ' H
  have hτmΓ : τm ∈ (Γ.fan c₀).cones := by
    have h1 := ConeComplex.Cobordism.map_mem_side (B := B) (z := -1) σ.2
      ((hm1 (facet i₀)).2 ⟨i₀, hi₀, rfl⟩).prop (hlem i₀ hi₀)
    have h2 := ((Set.ext_iff.1 (H c₀).1 _).2 h1).1
    rw [hτm]
    refine hull_image_mem_cones_of_omit (j₀ := i₀)
      (ConeComplex.linearIndependent_omit hli hr (hr0 i₀)) ?_ hi₀.not_ge
    exact (map_hull_image (gen := lift) (proj c₀) _) ▸ h2
  have hτpΓ : τp ∈ (Γ'.fan c₀).cones := by
    have h1 := ConeComplex.Cobordism.map_mem_side (B := B) (z := 1) σ.2
      ((hp1 (facet i₁)).2 ⟨i₁, hi₁, rfl⟩).prop (hlep i₁ hi₁)
    have h2 := ((Set.ext_iff.1 (H c₀).2.1 _).2 h1).1
    rw [hτp]
    refine hull_image_mem_cones_of_omit (j₀ := i₁)
      (ConeComplex.linearIndependent_omit hli hr (hr0 i₁)) ?_ hi₁.not_gt
    exact (map_hull_image (gen := lift) (proj c₀) _) ▸ h2
  have hm0 : K.cellLattice c₀ m ≠ 0 := by
    intro h0
    have hm00 : m = 0 := (linkMult_isIntegralLattice_cellLattice c₀).injective
      (h0.trans (map_zero _).symm)
    obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.1 hmprim
    rw [hm00, map_zero] at hf
    exact zero_ne_one hf
  have hneτ : ∀ τ : PointedCone ℝ (K.rays c₀ → ℝ), K.cellLattice c₀ m ∈ τ → τ ≠ ⊥ := by
    rintro τ hτ rfl
    exact hm0 ((Submodule.mem_bot _).1 hτ)
  have hsm := (ConeComplex.sum_primitiveGenerator_side hn hli hr (hr0 i₀)
    (fun i : Fin k => l ≤ i.val) hi₀.not_ge (Γ.fan c₀).lattice ((Γ.fan c₀).isToricCone hτmΓ)
    hτm).trans hmeq.symm
  have hsp : _ = m := ConeComplex.sum_primitiveGenerator_side hn hli hr (hr0 i₁)
    (fun i : Fin k => i.val < l) hi₁.not_gt (Γ'.fan c₀).lattice ((Γ'.fan c₀).isToricCone hτpΓ)
    hτp
  have hrpos : ∀ i : Fin k, i.val < l →
      0 < 1 / (∑ i, r i * w i) * r i ∧ -1 / (∑ i, r i * w i) * r i < 0 := by
    intro i hi
    rw [hrp i hi, mul_one, mul_one]
    exact ⟨div_pos one_pos hh, div_neg_of_neg_of_pos (by norm_num) hh⟩
  have hrneg : ∀ i : Fin k, l ≤ i.val →
      0 < -1 / (∑ i, r i * w i) * r i ∧ 1 / (∑ i, r i * w i) * r i < 0 := by
    intro i hi
    rw [hrn i hi, mul_neg_one, mul_neg_one, neg_pos, neg_neg_iff_pos]
    exact ⟨div_neg_of_neg_of_pos (by norm_num) hh, div_pos one_pos hh⟩
  obtain ⟨Γ'', hreg, h1, h2⟩ := ConeComplex.Cobordism.exists_common_star
    (A := {i : Fin k | l ≤ i.val}) (A' := {i : Fin k | i.val < l}) hli hσg
    (vertical_eq_sum_of_relation (g := lift) hr hh.ne' (-1))
    (vertical_eq_sum_of_relation (g := lift) hr hh.ne' 1) hrneg hrpos hτm hτp hΓ hΓ' hτmΓ hτpΓ
    hsm hsp H (hneτ _ hmτm) (hneτ _ hmτp) ⟨_, hmτm, hmpos⟩ ⟨_, hmτp, hmpos⟩
  exact ⟨Γ'', hτmΓ, hτpΓ, hneτ _ hmτm, hneτ _ hmτp, ⟨_, hmτm, hmpos⟩, ⟨_, hmτp, hmpos⟩, hreg, h1,
    h2, (ConeComplex.Subdivision.isSmoothStarSubdivision_iff hΓ).2 ⟨c₀, τm, _, _, _, h1⟩,
    (ConeComplex.Subdivision.isSmoothStarSubdivision_iff hΓ').2 ⟨c₀, τp, _, _, _, h2⟩,
    h1.ray_mem hsm, fun h => h2.eq_of_ray hsp (hl1 h), fun h => h1.eq_of_ray hsm (hlk1 h)⟩

end HodgeAtoms

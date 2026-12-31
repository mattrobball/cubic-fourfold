module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Boundary cones of the graph fan

For the simplicial graph fan of a regular projective subdivision, provided the fan has no
extra boundary faces (every cone lying in the graph of `ψ` projects to a cone of the
subdivision, and every cone lying in `t = 0` projects to a face of the orthant), the lower
boundary cones project to the cones of the subdivision and the upper boundary cones project
to the faces of the orthant; both families of boundary cones are closed under passing to
faces.
-/

public section

namespace HodgeAtoms

universe u

/-- Boundary of the graph fan: for a normalised support function `ψ` of a subdivision `Δ` and a
simplicial face-compatible fan family with support the prism over `ψ`, every cone inside a
prism cone, and no cone in the graph of `ψ` projecting outside `Δ` and no cone in `t = 0`
projecting outside the orthant faces, the projections of the lower boundary cones are the
cones of `Δ`, the projections of the upper boundary cones are the faces of the orthant, and
boundary cones (in either direction) are closed under faces. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_boundary"]
theorem ConeComplex.projectiveCobordismGraphFanBoundary {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ)
    (hψ : ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
      (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
      ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ))
    (hψle : ∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → ψ c v ≤ 0)
    (Bfan : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c))
    (hsupp : ∀ c, (Bfan c).support =
      {p : (K.rays c → ℝ) × ℝ | 0 ≤ p.1 ∧ ψ c p.1 ≤ p.2 ∧ p.2 ≤ 0})
    (hprism : ∀ c, ∀ σ ∈ (Bfan c).cones, ∃ σΔ ∈ (Δ.fan c).cones,
      ∃ τ : PointedCone ℝ (K.rays c → ℝ),
        τ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ)) ∧
        (σΔ : Set (K.rays c → ℝ)) ⊆ (τ : Set (K.rays c → ℝ)) ∧
        σ ≤ PointedCone.hull ℝ
          ((fun v => (v, ψ c v)) '' (σΔ : Set (K.rays c → ℝ)) ∪
            (fun v => (v, (0 : ℝ))) '' (τ : Set (K.rays c → ℝ))))
    (hbnd : (∀ c, ∀ σ ∈ (Bfan c).cones, (∀ p ∈ σ, p.2 = ψ c p.1) →
        σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ (Δ.fan c).cones) ∧
      (∀ c, ∀ σ ∈ (Bfan c).cones, (∀ p ∈ σ, p.2 = 0) →
        (σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf
          (PointedCone.positive ℝ (K.rays c → ℝ)))) :
    (∀ c, (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
        fanBoundaryCones (Bfan c) (0, -1) = (Δ.fan c).cones) ∧
    (∀ c, (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
        fanBoundaryCones (Bfan c) (0, 1) =
      {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))}) ∧
    (∀ c, ∀ σ ∈ fanBoundaryCones (Bfan c) (0, -1), ∀ τ, τ.IsFaceOf σ →
      τ ∈ fanBoundaryCones (Bfan c) (0, -1)) ∧
    (∀ c, ∀ σ ∈ fanBoundaryCones (Bfan c) (0, 1), ∀ τ, τ.IsFaceOf σ →
      τ ∈ fanBoundaryCones (Bfan c) (0, 1)) := by
  have hfg_relint : ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V),
      C.FG → ∃ p ∈ C, ∀ F : PointedCone ℝ V, F.IsFaceOf C → F ≠ C → p ∉ F := by
    intro V _ _ C hC
    rcases hC with ⟨s, hs⟩
    classical
    refine ⟨∑ v ∈ s, v, Submodule.sum_mem _ fun v hv => hs ▸ Submodule.subset_span hv, ?_⟩
    intro F hF hne hpF
    apply hne
    apply le_antisymm hF.le
    rw [← hs, Submodule.span_le]
    intro v hv
    have hsum : (1 : ℝ) • v + ∑ w ∈ s.erase v, w = ∑ w ∈ s, w := by
      rw [one_smul]
      exact Finset.add_sum_erase s (fun w => w) (Finset.mem_coe.mp hv)
    exact hF.mem_of_smul_add_mem (hs ▸ Submodule.subset_span hv)
      (Submodule.sum_mem _ fun w hw => hs ▸ Submodule.subset_span (Finset.mem_of_mem_erase hw))
      zero_lt_one (hsum ▸ hpF)
  have hmin_face : ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) {p : V},
      p ∈ C → ∃ F : PointedCone ℝ V, F.IsFaceOf C ∧ p ∈ F ∧
        ∀ G : PointedCone ℝ V, G.IsFaceOf F → G ≠ F → p ∉ G := by
    intro V _ _ C p hp
    let S : Set (PointedCone ℝ V) := {F | F.IsFaceOf C ∧ p ∈ F}
    refine ⟨C ⊓ sInf S, PointedCone.IsFaceOf.sInf S fun _ h => h.1,
      ⟨hp, Submodule.mem_sInf.mpr fun _ h => h.2⟩, ?_⟩
    intro G hG hne hpG
    exact hne (le_antisymm hG.le (le_trans inf_le_right (sInf_le ⟨hG.trans (PointedCone.IsFaceOf.sInf S fun _ h => h.1), hpG⟩)))
  have hlow_ev : ∀ c (p : (K.rays c → ℝ) × ℝ), p ∈ (Bfan c).support →
      ((∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • (0, -1) ∉ (Bfan c).support) ↔
        p.2 = ψ c p.1) := by
    intro c p hp
    constructor
    · intro hev
      rw [hsupp c] at hp
      by_contra hne
      have hlt : ψ c p.1 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hne)
      have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioo 0 (p.2 - ψ c p.1) :=
        Ioo_mem_nhdsGT (sub_pos.mpr hlt)
      obtain ⟨ε, ⟨hε0, hε1⟩, hnot⟩ := (h1.and hev).exists
      apply hnot
      rw [hsupp c]
      refine ⟨by simpa using hp.1, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_eq_mul, mul_neg, mul_one] <;>
        linarith [hp.2.2]
    · intro heq
      filter_upwards [self_mem_nhdsWithin] with ε hε hmem
      rw [hsupp c] at hmem
      have hε0 : 0 < ε := Set.mem_Ioi.mp hε
      have hle := hmem.2.1
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, smul_eq_mul, mul_neg, mul_one] at hle
      linarith
  have hup_ev : ∀ c (p : (K.rays c → ℝ) × ℝ), p ∈ (Bfan c).support →
      ((∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • (0, 1) ∉ (Bfan c).support) ↔
        p.2 = 0) := by
    intro c p hp
    constructor
    · intro hev
      rw [hsupp c] at hp
      by_contra hne
      have hlt : p.2 < 0 := lt_of_le_of_ne hp.2.2 hne
      have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioo 0 (-p.2) :=
        Ioo_mem_nhdsGT (neg_pos.mpr hlt)
      obtain ⟨ε, ⟨hε0, hε1⟩, hnot⟩ := (h1.and hev).exists
      apply hnot
      rw [hsupp c]
      refine ⟨by simpa using hp.1, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_eq_mul, mul_one] <;>
        linarith [hp.2.1]
    · intro heq
      filter_upwards [self_mem_nhdsWithin] with ε hε hmem
      rw [hsupp c] at hmem
      have hε0 : 0 < ε := Set.mem_Ioi.mp hε
      have hle := hmem.2.2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one] at hle
      linarith
  have hker_face : ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (σ : PointedCone ℝ V)
      (L : V →ₗ[ℝ] ℝ), (∀ q ∈ σ, 0 ≤ L q) →
      (σ ⊓ PointedCone.comap L ⊥).IsFaceOf σ := by
    intro V _ _ σ L hL
    refine ⟨inf_le_left, ?_⟩
    intro x y a hx hy ha hxy
    refine ⟨hx, ?_⟩
    have h0 : L (a • x + y) = 0 := hxy.2
    rw [map_add, map_smul, smul_eq_mul] at h0
    have hLx : 0 ≤ L x := hL x hx
    have hLy : 0 ≤ L y := hL y hy
    change L x = 0
    nlinarith
  have hlow_mem_le : ∀ c (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (σΔ : PointedCone ℝ (K.rays c → ℝ)),
      σ ∈ (Bfan c).cones → σΔ ∈ (Δ.fan c).cones →
      ∀ p ∈ σ, (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf σ → τ ≠ σ → p ∉ τ) →
      p.2 = ψ c p.1 → p.1 ∈ σΔ →
      (∀ q ∈ σ, q.2 = ψ c q.1 ∧ q.1 ∈ σΔ) := by
    intro c σ σΔ hσ hσΔ p hp hrel hp2 hp1
    obtain ⟨m, -, hm⟩ := hψ c σΔ hσΔ
    let L : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ :=
      LinearMap.snd ℝ (K.rays c → ℝ) ℝ - m.comp (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
    have hL : ∀ q ∈ σ, 0 ≤ L q := by
      intro q hq
      have hqs := (Bfan c).subset_support hσ hq
      rw [hsupp c] at hqs
      have hmq := (hm q.1 hqs.1).1
      show 0 ≤ q.2 - m q.1
      linarith [hqs.2.1]
    have hF := hker_face σ L hL
    have hpF : p ∈ σ ⊓ PointedCone.comap L ⊥ := by
      refine ⟨hp, ?_⟩
      have hps := (Bfan c).subset_support hσ hp
      rw [hsupp c] at hps
      have hmp := (hm p.1 hps.1).2.mpr hp1
      show p.2 - m p.1 = 0
      linarith
    have hFeq : σ ⊓ PointedCone.comap L ⊥ = σ :=
      by_contra fun hne => hrel _ hF hne hpF
    intro q hq
    have hqF : q ∈ σ ⊓ PointedCone.comap L ⊥ := hFeq.symm ▸ hq
    have hq0 : q.2 - m q.1 = 0 := hqF.2
    have hqs := (Bfan c).subset_support hσ hq
    rw [hsupp c] at hqs
    have hmq := hm q.1 hqs.1
    exact ⟨by linarith [hmq.1, hqs.2.1], hmq.2.mp (by linarith [hmq.1, hqs.2.1])⟩
  have hlow_iff : ∀ c (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ ∈ fanBoundaryCones (Bfan c) (0, -1) ↔
        σ ∈ (Bfan c).cones ∧ ∀ q ∈ σ, q.2 = ψ c q.1 := by
    intro c σ
    rw [mem_fanBoundaryCones]
    constructor
    · rintro ⟨hσ, p, hp, hrel, hev⟩
      refine ⟨hσ, ?_⟩
      have hps := (Bfan c).subset_support hσ hp
      have hp2 := (hlow_ev c p hps).mp hev
      have hp1_supp : p.1 ∈ (Δ.fan c).support := by
        rw [Δ.support_eq c, PointedCone.coe_positive, Set.mem_Ici]
        rw [hsupp c] at hps
        exact hps.1
      obtain ⟨σΔ, hσΔ, hp1⟩ := (Δ.fan c).mem_support.mp hp1_supp
      exact fun q hq => (hlow_mem_le c σ σΔ hσ hσΔ p hp hrel hp2 hp1 q hq).1
    · rintro ⟨hσ, hgr⟩
      refine ⟨hσ, ?_⟩
      obtain ⟨p, hp, hrel⟩ := hfg_relint σ ((Bfan c).isToricCone hσ).fg
      exact ⟨p, hp, hrel, (hlow_ev c p ((Bfan c).subset_support hσ hp)).mpr (hgr p hp)⟩
  have hup_iff : ∀ c (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ ∈ fanBoundaryCones (Bfan c) (0, 1) ↔
        σ ∈ (Bfan c).cones ∧ ∀ q ∈ σ, q.2 = 0 := by
    intro c σ
    rw [mem_fanBoundaryCones]
    constructor
    · rintro ⟨hσ, p, hp, hrel, hev⟩
      refine ⟨hσ, ?_⟩
      have hps := (Bfan c).subset_support hσ hp
      have hp2 := (hup_ev c p hps).mp hev
      let L : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ := -LinearMap.snd ℝ (K.rays c → ℝ) ℝ
      have hL : ∀ q ∈ σ, 0 ≤ L q := by
        intro q hq
        have hqs := (Bfan c).subset_support hσ hq
        rw [hsupp c] at hqs
        show 0 ≤ -q.2
        linarith [hqs.2.2]
      have hF := hker_face σ L hL
      have hpF : p ∈ σ ⊓ PointedCone.comap L ⊥ := by
        refine ⟨hp, ?_⟩
        show -p.2 = 0
        linarith
      have hFeq : σ ⊓ PointedCone.comap L ⊥ = σ :=
        by_contra fun hne => hrel _ hF hne hpF
      intro q hq
      have hqF : q ∈ σ ⊓ PointedCone.comap L ⊥ := hFeq.symm ▸ hq
      have hq0 : -q.2 = 0 := hqF.2
      linarith
    · rintro ⟨hσ, hz⟩
      refine ⟨hσ, ?_⟩
      obtain ⟨p, hp, hrel⟩ := hfg_relint σ ((Bfan c).isToricCone hσ).fg
      exact ⟨p, hp, hrel, (hup_ev c p ((Bfan c).subset_support hσ hp)).mpr (hz p hp)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    ext σΔ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hσc, hgr⟩ := (hlow_iff c σ).mp hσ
      exact hbnd.1 c σ hσc hgr
    · intro hσΔ
      obtain ⟨v₀, hv₀, hrel₀⟩ := hfg_relint σΔ ((Δ.fan c).isToricCone hσΔ).fg
      have hv₀_nonneg : 0 ≤ v₀ := by
        have hv₀s := (Δ.fan c).subset_support hσΔ hv₀
        rw [Δ.support_eq c, PointedCone.coe_positive, Set.mem_Ici] at hv₀s
        exact hv₀s
      have hp₀_supp : (v₀, ψ c v₀) ∈ (Bfan c).support := by
        rw [hsupp c]
        exact ⟨hv₀_nonneg, le_rfl, hψle c v₀ hv₀_nonneg⟩
      obtain ⟨σ, hσ, hp₀⟩ := (Bfan c).mem_support.mp hp₀_supp
      obtain ⟨τ₀, hτ₀_face, hp₀τ, hrelτ⟩ := hmin_face σ hp₀
      have hτ₀c : τ₀ ∈ (Bfan c).cones := (Bfan c).mem_of_isFaceOf hσ hτ₀_face
      have hτ₀_mem := hlow_mem_le c τ₀ σΔ hτ₀c hσΔ (v₀, ψ c v₀) hp₀τ hrelτ rfl hv₀
      have hτ₀_bnd : τ₀ ∈ fanBoundaryCones (Bfan c) (0, -1) :=
        (hlow_iff c τ₀).mpr ⟨hτ₀c, fun q hq => (hτ₀_mem q hq).1⟩
      refine ⟨τ₀, hτ₀_bnd, ?_⟩
      have hmap_le : τ₀.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ≤ σΔ := by
        rintro _ ⟨q, hq, rfl⟩
        exact (hτ₀_mem q hq).2
      have hmap_mem : τ₀.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ (Δ.fan c).cones :=
        hbnd.1 c τ₀ hτ₀c fun q hq => (hτ₀_mem q hq).1
      have hmap_face : (τ₀.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf σΔ := by
        have hinf := (Δ.fan c).inf_isFaceOf_left hσΔ hmap_mem
        rwa [inf_eq_right.mpr hmap_le] at hinf
      exact by_contra fun hne => hrel₀ _ hmap_face hne ⟨(v₀, ψ c v₀), hp₀τ, rfl⟩
  · intro c
    ext τ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hσc, hz⟩ := (hup_iff c σ).mp hσ
      exact hbnd.2 c σ hσc hz
    · intro hτ
      have : Finite K.Ray := K.isRegular.finite_ray
      have : Fintype (K.rays c) := Fintype.ofFinite (K.rays c)
      classical
      let S : Finset (K.rays c) := Finset.univ.filter fun r => Pi.single r (1 : ℝ) ∈ τ
      let v₀ : K.rays c → ℝ := ∑ r ∈ S, Pi.single r (1 : ℝ)
      have hv₀ : v₀ ∈ τ := Submodule.sum_mem _ fun r hr => (Finset.mem_filter.mp hr).2
      have hsingle_nonneg : ∀ r : K.rays c, (Pi.single r (1 : ℝ) : K.rays c → ℝ) ∈
          PointedCone.positive ℝ (K.rays c → ℝ) := fun r => by
        rw [PointedCone.mem_positive]
        intro s
        by_cases h : s = r <;> simp [h]
      have hrel₀ : ∀ F : PointedCone ℝ (K.rays c → ℝ), F.IsFaceOf τ → F ≠ τ → v₀ ∉ F := by
        intro F hF hne hv₀F
        apply hne
        apply le_antisymm hF.le
        intro w hw
        have hw_nonneg : 0 ≤ w := by
          have := hτ.le hw
          rwa [PointedCone.mem_positive] at this
        have hw_eq : w = ∑ r : K.rays c, w r • (Pi.single r (1 : ℝ) : K.rays c → ℝ) := by
          ext s
          simp [Pi.single_apply]
        rw [hw_eq]
        refine Submodule.sum_mem _ fun r _ => ?_
        by_cases hwr : w r = 0
        · simp [hwr]
        · have hwr_pos : 0 < w r := lt_of_le_of_ne (hw_nonneg r) (Ne.symm hwr)
          have hsum_w : w r • (Pi.single r (1 : ℝ) : K.rays c → ℝ) +
              ∑ s ∈ Finset.univ.erase r, w s • Pi.single s (1 : ℝ) = w :=
            (Finset.add_sum_erase Finset.univ
              (fun s => w s • (Pi.single s (1 : ℝ) : K.rays c → ℝ))
              (Finset.mem_univ r)).trans hw_eq.symm
          have hrest_pos : (∑ s ∈ Finset.univ.erase r, w s • (Pi.single s (1 : ℝ) : K.rays c → ℝ)) ∈
              PointedCone.positive ℝ (K.rays c → ℝ) :=
            Submodule.sum_mem _ fun s _ =>
              PointedCone.smul_mem (PointedCone.positive ℝ (K.rays c → ℝ)) (hw_nonneg s) (hsingle_nonneg s)
          have hr_mem_τ : (Pi.single r (1 : ℝ) : K.rays c → ℝ) ∈ τ :=
            hτ.mem_of_smul_add_mem (hsingle_nonneg r) hrest_pos hwr_pos (by rwa [hsum_w])
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_mem_τ⟩
          have hsum_v : (1 : ℝ) • (Pi.single r (1 : ℝ) : K.rays c → ℝ) +
              ∑ s ∈ S.erase r, Pi.single s (1 : ℝ) = v₀ := by
            rw [one_smul]
            exact Finset.add_sum_erase S (fun s => (Pi.single s (1 : ℝ) : K.rays c → ℝ)) hrS
          have hrest_τ : (∑ s ∈ S.erase r, (Pi.single s (1 : ℝ) : K.rays c → ℝ)) ∈ τ :=
            Submodule.sum_mem _ fun s hs => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).2
          have hr_mem_F : (Pi.single r (1 : ℝ) : K.rays c → ℝ) ∈ F :=
            hF.mem_of_smul_add_mem hr_mem_τ hrest_τ zero_lt_one (by rwa [hsum_v])
          exact PointedCone.smul_mem F (hw_nonneg r) hr_mem_F
      have hv₀_nonneg : 0 ≤ v₀ := by
        have := hτ.le hv₀
        rwa [PointedCone.mem_positive] at this
      have hp₀_supp : (v₀, (0 : ℝ)) ∈ (Bfan c).support := by
        rw [hsupp c]
        exact ⟨hv₀_nonneg, hψle c v₀ hv₀_nonneg, le_rfl⟩
      obtain ⟨σ, hσ, hp₀⟩ := (Bfan c).mem_support.mp hp₀_supp
      obtain ⟨τ₀, hτ₀_face, hp₀τ, hrelτ⟩ := hmin_face σ hp₀
      have hτ₀c : τ₀ ∈ (Bfan c).cones := (Bfan c).mem_of_isFaceOf hσ hτ₀_face
      have hτ₀_bnd : τ₀ ∈ fanBoundaryCones (Bfan c) (0, 1) := by
        rw [mem_fanBoundaryCones]
        exact ⟨hτ₀c, (v₀, 0), hp₀τ, hrelτ, (hup_ev c (v₀, 0) hp₀_supp).mpr rfl⟩
      have hτ₀z : ∀ q ∈ τ₀, q.2 = 0 := ((hup_iff c τ₀).mp hτ₀_bnd).2
      have hmap_faceP : (τ₀.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf
          (PointedCone.positive ℝ (K.rays c → ℝ)) := hbnd.2 c τ₀ hτ₀c hτ₀z
      refine ⟨τ₀, hτ₀_bnd, le_antisymm ?_ ?_⟩
      · have hG_face : (τ₀ ⊓ PointedCone.comap (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) τ).IsFaceOf τ₀ := by
          refine ⟨inf_le_left, ?_⟩
          intro x y a hx hy ha hxy
          refine ⟨hx, ?_⟩
          have hxP : x.1 ∈ PointedCone.positive ℝ (K.rays c → ℝ) := by
            have hxs := (Bfan c).subset_support hτ₀c hx
            rw [hsupp c] at hxs
            rw [PointedCone.mem_positive]
            exact hxs.1
          have hyP : y.1 ∈ PointedCone.positive ℝ (K.rays c → ℝ) := by
            have hys := (Bfan c).subset_support hτ₀c hy
            rw [hsupp c] at hys
            rw [PointedCone.mem_positive]
            exact hys.1
          have hxyτ : a • x.1 + y.1 ∈ τ := hxy.2
          exact hτ.mem_of_smul_add_mem hxP hyP ha hxyτ
        have hG_eq : τ₀ ⊓ PointedCone.comap (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) τ = τ₀ :=
          by_contra fun hne => hrelτ _ hG_face hne ⟨hp₀τ, hv₀⟩
        rintro _ ⟨q, hq, rfl⟩
        exact (hG_eq.symm ▸ hq).2
      · have hinf_face : (τ ⊓ τ₀.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).IsFaceOf τ :=
          ⟨inf_le_left, fun hx hy ha hxy =>
            ⟨hx, hmap_faceP.mem_of_smul_add_mem (hτ.le hx) (hτ.le hy) ha hxy.2⟩⟩
        have hinf_eq : τ ⊓ τ₀.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = τ :=
          by_contra fun hne => hrel₀ _ hinf_face hne ⟨hv₀, (v₀, 0), hp₀τ, rfl⟩
        exact hinf_eq ▸ inf_le_right
  · intro c σ hσ τ hτ
    obtain ⟨hσc, hgr⟩ := (hlow_iff c σ).mp hσ
    exact (hlow_iff c τ).mpr ⟨(Bfan c).mem_of_isFaceOf hσc hτ, fun q hq => hgr q (hτ.le hq)⟩
  · intro c σ hσ τ hτ
    obtain ⟨hσc, hz⟩ := (hup_iff c σ).mp hσ
    exact (hup_iff c τ).mpr ⟨(Bfan c).mem_of_isFaceOf hσc hτ, fun q hq => hz q (hτ.le hq)⟩

end HodgeAtoms

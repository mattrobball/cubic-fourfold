module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.circuit_star_exchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_helpers
import Mathlib.Data.Fintype.Sets
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement.star_exchange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# One exchange step between consecutive cuts of a π-nonsingular cobordism

Consecutive cuts of the circuit ordering of a projective π-nonsingular simplicial cobordism
have a common smooth star refinement (Abramovich-Matsuki-Rashid, proof of Theorem 6.1, with
Matsuki's erratum).
-/

public section

namespace HodgeAtoms

universe u

open Filter Topology TauCeti.Toric

namespace ConeComplex.Cobordism

/-- Consecutive cuts of an ordering of the circuits of a projective π-nonsingular simplicial
cobordism (with the properties produced by `cobordism_ordering`) have a common regular smooth
star refinement: a regular subdivision that is a smooth star subdivision of each of them. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement"]
theorem ordering_step_refinement {K : ConeComplex.{u}} {B : K.Cobordism}
    (hpi : B.IsPiNonsingular) (hproj : B.IsProjective)
    {m : ℕ} (σ : Fin m → OrderingCircuit B) (Γ : Fin (m + 1) → K.Subdivision)
    (hcov : ∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ)
    (hdisj : ∀ i j, i ≠ j → ∀ c τ, IsOrderingCircuitCopy B (σ i) c τ →
      ¬ IsOrderingCircuitCopy B (σ j) c τ)
    (h0 : Γ 0 = B.lower) (hlast : Γ (Fin.last m) = B.upper)
    (hcut : ∀ (k : Fin (m + 1)) c, ((Γ k).fan c).cones = OrderingCut B σ k c)
    (hlow : ∀ (i : Fin m) c, OrderingStarBoundary B (σ i) c (0, -1) ⊆
      ((Γ i.castSucc).fan c).cones)
    (hup : ∀ (i : Fin m) c, OrderingStarBoundary B (σ i) c (0, 1) ⊆
      ((Γ i.succ).fan c).cones)
    (hstep : ∀ (i : Fin m) c, ((Γ i.succ).fan c).cones =
      (((Γ i.castSucc).fan c).cones \
        (OrderingStarBoundary B (σ i) c (0, -1) \ OrderingStarBoundary B (σ i) c (0, 1))) ∪
        OrderingStarBoundary B (σ i) c (0, 1))
    (hΓ : ∀ k c, ((Γ k).fan c).IsRegular) (i : Fin m) :
    ∃ (Γ'' : K.Subdivision) (c₀ : K.Cell) (τm τp : PointedCone ℝ (K.rays c₀ → ℝ))
      (hm : τm ∈ ((Γ i.castSucc).fan c₀).cones) (hp : τp ∈ ((Γ i.succ).fan c₀).cones)
      (hm₀ : τm ≠ ⊥) (hp₀ : τp ≠ ⊥)
      (hmpos : ∃ x ∈ τm, ∀ j, 0 < x j) (hppos : ∃ x ∈ τp, ∀ j, 0 < x j),
      (∀ c, (Γ''.fan c).IsRegular) ∧
      Γ''.IsSmoothStarSubdivisionAt (Γ i.castSucc) (hΓ i.castSucc) c₀ τm hm hm₀ hmpos ∧
      Γ''.IsSmoothStarSubdivisionAt (Γ i.succ) (hΓ i.succ) c₀ τp hp hp₀ hppos ∧
      ∀ c, K.faceLE c₀ c ↔ ∃ τ, IsOrderingCircuitCopy B (σ i) c τ := by
  classical
  -- The fully supported copy of `σ i`: minimal cell `c₀` and circuit cone there.
  set x : OrderingCircuit B := σ i with hx_def
  have hx_circ : IsCircuit B x.1 x.2.1 := x.2.2
  have hx_mem : x.2.1 ∈ (B.fan x.1).cones := (isCircuit_iff.1 hx_circ).1.1
  let xCell : B.CellCone := ⟨x.1, x.2.1, hx_mem⟩
  obtain ⟨yc, ⟨hxy, hy_full⟩, -⟩ := xCell.existsUnique_isFaceRestriction_isFullySupported
  set c₀ : K.Cell := yc.cell with hc₀_def
  set scone : (B.fan c₀).cones := ⟨yc.cone, yc.mem⟩ with hscone_def
  have hs_circ : B.IsCircuit c₀ scone.1 :=
    (isCircuit_iff_of_isFaceRestriction hxy).1 hx_circ
  have hs_copy : IsOrderingCircuitCopy B x c₀ scone.1 :=
    isOrderingCircuitCopy_iff.2 ⟨hs_circ, yc.mem, hx_mem,
      CellCone.toGlobal_eq_toGlobal_iff.2 (Relation.EqvGen.rel _ _ hxy).symm⟩
  -- A point of the minimal circuit with all base coordinates positive.
  have hnonneg : ∀ v ∈ yc.cone, ∀ r : K.rays c₀, 0 ≤ v.1 r := by
    intro v hv r
    have hmem : v.1 ∈ Prod.fst '' (B.fan c₀).support :=
      ⟨v, (B.fan c₀).subset_support yc.mem hv, rfl⟩
    rw [B.image_support c₀] at hmem
    exact (PointedCone.mem_positive _ _).1 hmem r
  have hmin : ∃ p ∈ scone.1, ∀ r, 0 < p.1 r := by
    have : Finite K.Ray := PreConeComplex.IsRegular.finite_ray K.isRegular
    let : Fintype (K.rays c₀) := Fintype.ofFinite _
    have hfull := CellCone.isFullySupported_iff.1 hy_full
    choose vf hvf_mem hvf_ne using hfull
    refine ⟨∑ r, vf r, Submodule.sum_mem _ fun r _ => hvf_mem r, ?_⟩
    intro r
    have hsum : (∑ s, vf s).1 r = ∑ s, (vf s).1 r := by
      simp [Prod.fst_sum]
    rw [hsum]
    have hle : (vf r).1 r ≤ ∑ s, (vf s).1 r :=
      Finset.single_le_sum (fun s _ => hnonneg (vf s) (hvf_mem s) r) (Finset.mem_univ r)
    have hpos : 0 < (vf r).1 r :=
      lt_of_le_of_ne (hnonneg (vf r) (hvf_mem r) r) (fun h => hvf_ne r h.symm)
    linarith
  -- Apply the circuit star exchange at the minimal copy.
  have hex := ConeComplex.Cobordism.circuit_star_exchange B hpi c₀ scone hs_circ hmin
  obtain ⟨k, l, ρ, v, w, hl0, hlk, hprim, hmain⟩ := hex
  obtain ⟨hm_eq, hsum_pos, huniq, hmax_low, hmax_up, hmaxp_low, hmaxp_up, hfacet,
    hm_prim, hm_in_m, hm_in_p, hm_allpos, hτp_ray, hτm_ray, hmain2⟩ := hmain
  set proj : ∀ c : K.Cell, ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] (K.rays c → ℝ) :=
    fun c => LinearMap.fst ℝ (K.rays c → ℝ) ℝ with hproj_def
  set lift : Fin k → (K.rays c₀ → ℝ) × ℝ := fun i => (K.cellLattice c₀ (v i), w i) with hlift_def
  set τm : PointedCone ℝ (K.rays c₀ → ℝ) :=
    (PointedCone.hull ℝ (lift '' {j | l ≤ j.val})).map (proj c₀) with hτm_def
  set τp : PointedCone ℝ (K.rays c₀ → ℝ) :=
    (PointedCone.hull ℝ (lift '' {j | j.val < l})).map (proj c₀) with hτp_def
  set containsCopy : ∀ (c : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
      (δ : PointedCone ℝ (K.rays c → ℝ)), Prop := fun c τ δ =>
    K.faceLE c₀ c ∧ ∃ (h : K.rays c₀ ⊆ K.rays c) (t : PointedCone ℝ (K.rays c → ℝ)),
      (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) ∧
        t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ ∧ t ≤ δ with hcontainsCopy_def
  set side : ∀ (c : K.Cell) (z : ℝ) (τ : PointedCone ℝ (K.rays c₀ → ℝ)),
      Set (PointedCone ℝ (K.rays c → ℝ)) := fun c z τ =>
    {δ : PointedCone ℝ (K.rays c → ℝ) | K.faceLE c₀ c ∧
      ∃ (h : K.rays c₀ ⊆ K.rays c) (s : (B.fan c).cones),
        (∀ x ∈ s.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) ∧
        s.1.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = scone.1 ∧
        ∃ γ ∈ fanBoundaryCones
          (Fan.ofCone (B.fan c).lattice ((B.fan c).isToricCone s.2)) (0, z),
          containsCopy c τ (γ.map (proj c)) ∧
          ∃ a ∈ (B.fan c).cones, a ⊓ s.1 = ⊥ ∧ a ⊔ s.1 ∈ (B.fan c).cones ∧
            δ = γ.map (proj c) ⊔ a.map (proj c)} with hside_def
  have key : ∀ c : K.Cell,
      {δ ∈ ((Γ i.castSucc).fan c).cones | containsCopy c τm δ} = side c (-1) τm ∧
      {δ ∈ ((Γ i.succ).fan c).cones | containsCopy c τp δ} = side c 1 τp ∧
      {δ ∈ ((Γ i.castSucc).fan c).cones | ¬ containsCopy c τm δ} =
        {δ ∈ ((Γ i.succ).fan c).cones | ¬ containsCopy c τp δ} := by
    intro c
    have hcopy_facele : ∀ (s' : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
        (hs' : s' ∈ (B.fan c).cones), IsOrderingCircuitCopy B x c s' → K.faceLE c₀ c := by
      intro s' hs' hcopy
      obtain ⟨-, htmem, hxmem, hteq⟩ := isOrderingCircuitCopy_iff.1 hcopy
      obtain ⟨y', ⟨hy'restr, hy'full⟩, -⟩ :=
        (⟨c, s', hs'⟩ : B.CellCone).existsUnique_isFaceRestriction_isFullySupported
      have hy'glob : y'.toGlobal = yc.toGlobal := by
        have h1 : Relation.EqvGen CellCone.IsFaceRestriction y' ⟨c, s', hs'⟩ :=
          .symm _ _ (.rel _ _ hy'restr)
        have h2 : Relation.EqvGen CellCone.IsFaceRestriction ⟨c, s', hs'⟩ xCell :=
          CellCone.toGlobal_eq_toGlobal_iff.1 hteq
        have h3 : Relation.EqvGen CellCone.IsFaceRestriction xCell yc :=
          .rel _ _ hxy
        apply CellCone.toGlobal_eq_toGlobal_iff.2
        apply Relation.EqvGen.trans _ _ _ h1
        apply Relation.EqvGen.trans _ _ _ h2
        exact h3
      have hy'eq : y' = yc :=
        (existsUnique_minimalCellCone yc.toGlobal).unique ⟨hy'glob, hy'full⟩ ⟨rfl, hy_full⟩
      subst hy'eq
      have hf := (CellCone.isFaceRestriction_iff.1 hy'restr).1
      rwa [← hc₀_def] at hf
    by_cases hface : K.faceLE c₀ c
    · obtain ⟨-, -, -, -, -, hrays_sub, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
      have hsub : K.rays c₀ ⊆ K.rays c := hrays_sub c c₀ hface
      let rBase : (K.rays c → ℝ) →ₗ[ℝ] (K.rays c₀ → ℝ) :=
        LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)
      let rTot : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ((K.rays c₀ → ℝ) × ℝ) :=
        rBase.prodMap LinearMap.id
      let eBase : (K.rays c₀ → ℝ) →ₗ[ℝ] (K.rays c → ℝ) :=
        { toFun := fun u r => if hr : r.1 ∈ K.rays c₀ then u ⟨r.1, hr⟩ else 0
          map_add' := fun u v => by ext r; split_ifs with hr <;> simp [hr]
          map_smul' := fun a u => by ext r; split_ifs with hr <;> simp [hr] }
      let eTot : ((K.rays c₀ → ℝ) × ℝ) →ₗ[ℝ] ((K.rays c → ℝ) × ℝ) :=
        eBase.prodMap LinearMap.id
      have hre : ∀ w, rTot (eTot w) = w := fun w => by
        ext r
        · simp [rTot, rBase, eTot, eBase, r.2]
        · simp [rTot, eTot]
      have her : ∀ v, (∀ r : K.rays c, r.1 ∉ K.rays c₀ → v.1 r = 0) → eTot (rTot v) = v := by
        intro v hv
        ext r
        · by_cases hr : r.1 ∈ K.rays c₀
          · simp [rTot, rBase, eTot, eBase, hr]
          · simp [rTot, rBase, eTot, eBase, hr, hv r hr]
        · simp [rTot, eTot]
      have hσmem : scone.1 ∈ (B.fan c₀).cones := scone.2
      have himg : scone.1 ∈ (fun σ => σ.map
            ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id)) ''
          {σ | σ ∈ (B.fan c).cones ∧ ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v.1 r = 0} := by
        rw [← B.face_compat c c₀ hsub hface]
        exact hσmem
      obtain ⟨s₁cone, ⟨hs₁mem, hs₁van⟩, hs₁map⟩ := himg
      set s₁ : (B.fan c).cones := ⟨s₁cone, hs₁mem⟩ with hs₁_def
      have hs₁map' : s₁.1.map rTot = scone.1 := hs₁map
      have hs₁eq : s₁.1 = scone.1.map eTot := by
        have htmp : (s₁.1.map rTot).map eTot = s₁.1 := by
          ext v; constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [her u (hs₁van u hu)] using hu
          · intro hv; exact ⟨rTot v, ⟨v, hv, rfl⟩, her v (hs₁van v hv)⟩
        rw [hs₁map'] at htmp; exact htmp.symm
      have hscone1 : scone.1 = yc.cone := rfl
      have hcopy_unique : ∀ (s' : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
          (hs' : s' ∈ (B.fan c).cones), IsOrderingCircuitCopy B x c s' → s' = s₁.1 := by
        intro s' hs' hcopy
        obtain ⟨-, htmem, hxmem, hteq⟩ := isOrderingCircuitCopy_iff.1 hcopy
        obtain ⟨y', ⟨hy'restr, hy'full⟩, -⟩ :=
          (⟨c, s', hs'⟩ : B.CellCone).existsUnique_isFaceRestriction_isFullySupported
        have hy'glob : y'.toGlobal = yc.toGlobal := by
          have h1 : Relation.EqvGen CellCone.IsFaceRestriction y' ⟨c, s', hs'⟩ :=
            .symm _ _ (.rel _ _ hy'restr)
          have h2 : Relation.EqvGen CellCone.IsFaceRestriction ⟨c, s', hs'⟩ xCell :=
            CellCone.toGlobal_eq_toGlobal_iff.1 hteq
          have h3 : Relation.EqvGen CellCone.IsFaceRestriction xCell yc :=
            .rel _ _ hxy
          apply CellCone.toGlobal_eq_toGlobal_iff.2
          apply Relation.EqvGen.trans _ _ _ h1
          apply Relation.EqvGen.trans _ _ _ h2
          exact h3
        have hy'eq : y' = yc :=
          (existsUnique_minimalCellCone yc.toGlobal).unique ⟨hy'glob, hy'full⟩ ⟨rfl, hy_full⟩
        subst hy'eq
        obtain ⟨-, hsub', hs'van, heq⟩ := CellCone.isFaceRestriction_iff.1 hy'restr
        have hmap' : s'.map rTot = scone.1 := heq.symm
        have htmp : (s'.map rTot).map eTot = s' := by
          ext v; constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [her u (hs'van u hu)] using hu
          · intro hv; exact ⟨rTot v, ⟨v, hv, rfl⟩, her v (hs'van v hv)⟩
        rw [hmap'] at htmp
        exact htmp.symm.trans hs₁eq.symm
      have hlift_ne : ∀ i, lift i ≠ 0 := by
        intro i hi
        have hv0 : v i = 0 := by
          funext r
          have hr : ((v i r : ℤ) : ℝ) = 0 := by
            have h1 := congrFun (congrArg Prod.fst hi) r
            simpa [hlift_def] using h1
          exact Int.cast_eq_zero.1 hr
        exact TauCeti.IsPrimitive.ne_zero (hprim i).1 hv0
      have hlift_indep : LinearIndependent ℝ lift := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hbase : ∑ j, g j • K.cellLattice c₀ (v j) = 0 := by
          have h1 := congrArg Prod.fst hg
          simpa [Prod.fst_sum, hlift_def] using h1
        obtain ⟨t, ht⟩ := (huniq g).1 hbase
        have hheight : ∑ j, g j * w j = 0 := by
          have h1 := congrArg Prod.snd hg
          simpa [Prod.snd_sum, hlift_def, smul_eq_mul] using h1
        have hHpos : 0 < ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j := hsum_pos
        have htsum : ∑ j, g j * w j =
            t * ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ht j]; ring
        rw [htsum] at hheight
        have ht0 : t = 0 := (mul_eq_zero.1 hheight).resolve_right (ne_of_gt hHpos)
        rw [ht i, ht0, zero_mul]
      obtain ⟨Sσ, hSσfin, hSσli, hSσeq⟩ := B.isSimplicial c₀ scone.1 scone.2
      have hrangeσ : Set.range ((↑) : ↥Sσ → ((K.rays c₀ → ℝ) × ℝ)) = Sσ := by
        ext y
        constructor
        · rintro ⟨⟨y', hy'⟩, rfl⟩; exact hy'
        · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
      have hCσ : scone.1 = PointedCone.hull ℝ (Set.range ((↑) : ↥Sσ → ((K.rays c₀ → ℝ) × ℝ))) := by
        rw [hrangeσ]; exact hSσeq.symm
      have hray : ∀ v' ∈ Sσ, ∃ i, (ρ i).toPointedCone = PointedCone.hull ℝ {v'} := by
        intro v' hv'
        have : Fintype ↥Sσ := hSσfin.fintype
        have hv'0 : v' ≠ 0 := by
          intro h0
          have h1 := (Fintype.linearIndependent_iff.1 hSσli.linearIndependent)
            (Pi.single ⟨v', hv'⟩ 1) (by simp [Pi.single_apply, h0]) ⟨v', hv'⟩
          simp at h1
        have hfacev : (PointedCone.hull ℝ {v'}).IsFaceOf scone.1 := by
          have h1 := PointedCone.isFaceOf_hull_image hSσli.linearIndependent hCσ
            ({⟨v', hv'⟩} : Set ↥Sσ)
          have h2 : ((↑) : ↥Sσ → ((K.rays c₀ → ℝ) × ℝ)) '' {⟨v', hv'⟩} = {v'} := by
            simp
          exact (congrArg (PointedCone.hull ℝ) h2) ▸ h1
        have hfin1 : Module.finrank ℝ
            (Submodule.span ℝ ((PointedCone.hull ℝ {v'} : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) : Set ((K.rays c₀ → ℝ) × ℝ))) = 1 := by
          have hspan : Submodule.span ℝ ((PointedCone.hull ℝ {v'} : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) : Set ((K.rays c₀ → ℝ) × ℝ)) =
              Submodule.span ℝ {v'} := by
            apply le_antisymm
            · refine Submodule.span_le.2 (fun y hy => ?_)
              obtain ⟨c, -, rfl⟩ := PointedCone.mem_hull_singleton.1 hy
              exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v')
            · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
              have hv'mem : v' ∈ ((PointedCone.hull ℝ {v'} : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) : Set ((K.rays c₀ → ℝ) × ℝ)) :=
                Submodule.subset_span (Set.mem_singleton_iff.2 rfl)
              exact Submodule.subset_span hv'mem
          rw [hspan]
          apply le_antisymm
          · exact finrank_span_le_card ({v'} : Set ((K.rays c₀ → ℝ) × ℝ))
          · rw [Nat.succ_le_iff, Module.finrank_pos_iff]
            use ⟨v', Submodule.mem_span_singleton_self v'⟩, 0
            exact Subtype.coe_ne_coe.mp (by simp [hv'0])
        refine ⟨ρ.symm ⟨⟨PointedCone.hull ℝ {v'}, hfacev⟩, hfin1⟩, ?_⟩
        rw [Equiv.apply_symm_apply]
      have hscone_hull : scone.1 = PointedCone.hull ℝ (lift '' Set.univ) := by
        apply le_antisymm
        · rw [← hSσeq]
          refine Submodule.span_le.2 (fun x hxS => ?_)
          obtain ⟨i, hi⟩ := hray x hxS
          have hσsal : (scone.1 : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient :=
            TauCeti.Toric.IsToricCone.salient ((B.fan c₀).isToricCone scone.2)
          have hle : (ρ i).toPointedCone ≤ scone.1 := ((ρ i).val.isFaceOf).le
          have hsalient : ((ρ i).toPointedCone : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient := by
            intro y hy hyne hyneg
            exact hσsal y (hle hy) hyne (hle hyneg)
          have heq : (ρ i).toPointedCone = PointedCone.hull ℝ {lift i} :=
            TauCeti.Toric.ToricRay.eq_hull_singleton (ρ i) hsalient (hprim i).2 (hlift_ne i)
          have hxmem : x ∈ (ρ i).toPointedCone :=
            hi.symm ▸ Submodule.subset_span (Set.mem_singleton_iff.2 rfl)
          rw [heq] at hxmem
          have hsub : ({lift i} : Set _) ⊆ lift '' Set.univ :=
            Set.singleton_subset_iff.2 ⟨i, Set.mem_univ i, rfl⟩
          exact Submodule.span_mono hsub hxmem
        · refine Submodule.span_le.2 (fun y hy => ?_)
          obtain ⟨i, -, rfl⟩ := hy
          exact (((ρ i).val.isFaceOf).le) (hprim i).2
      set gen : Fin k → (K.rays c → ℝ) × ℝ := fun i => eTot (lift i) with hgen_def
      have hinj_eTot : Function.Injective eTot := by
        intro a b hab
        have h2 := congrArg rTot hab
        rwa [hre a, hre b] at h2
      have hgen_indep : LinearIndependent ℝ gen := by
        have hl2 := Fintype.linearIndependent_iff.1 hlift_indep
        rw [Fintype.linearIndependent_iff]
        intro a ha i
        have h2 : eTot (∑ j, a j • lift j) = 0 := by
          rw [map_sum, ← ha]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
        have h3 : (∑ j, a j • lift j) = 0 := hinj_eTot (by simpa using h2)
        exact hl2 a h3 i
      have hs₁_hull : s₁.1 = PointedCone.hull ℝ (gen '' Set.univ) := by
        rw [hs₁eq, hscone_hull]
        simp only [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image]
        congr 2
      have hHpos : 0 < ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j := hsum_pos
      have hrel : ∑ i, (if i.val < l then (1 : ℝ) else -1) • gen i =
          (0, ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j) := by
        have hsumlift : ∑ i, (if i.val < l then (1 : ℝ) else -1) • lift i =
            (0, ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j) := by
          apply Prod.ext
          · have hmeq : (∑ i, (if i.val < l then v i else 0)) =
                ∑ i, (if l ≤ i.val then v i else 0) := hm_eq
            have hrcast : ∀ r : K.rays c₀,
                (∑ i, (if i.val < l then ((v i r : ℤ) : ℝ) else 0)) =
                  ∑ i, (if l ≤ i.val then ((v i r : ℤ) : ℝ) else 0) := by
              intro r
              have hr := congrFun hmeq r
              rw [Finset.sum_apply, Finset.sum_apply] at hr
              have hr2 := congrArg (fun z : ℤ => ((z : ℝ))) hr
              rw [Int.cast_sum, Int.cast_sum] at hr2
              have e1 : ∀ i : Fin k, (((if i.val < l then v i else 0) r : ℤ) : ℝ) =
                  (if i.val < l then ((v i r : ℤ) : ℝ) else 0) := by
                intro i
                by_cases hc : i.val < l <;> simp [hc]
              have e2 : ∀ i : Fin k, (((if l ≤ i.val then v i else 0) r : ℤ) : ℝ) =
                  (if l ≤ i.val then ((v i r : ℤ) : ℝ) else 0) := by
                intro i
                by_cases hc : l ≤ i.val <;> simp [hc]
              rw [Finset.sum_congr rfl (fun i _ => e1 i)] at hr2
              rw [Finset.sum_congr rfl (fun i _ => e2 i)] at hr2
              exact hr2
            funext r
            simp only [Prod.fst_sum, Prod.smul_fst, hlift_def, Finset.sum_apply, Pi.zero_apply,
              Pi.smul_apply]
            show (∑ i, (if i.val < l then (1 : ℝ) else -1) • ((v i r : ℤ) : ℝ)) = 0
            have hsplit : ∀ r : K.rays c₀,
                (∑ i, (if i.val < l then (1 : ℝ) else -1) • ((v i r : ℤ) : ℝ)) =
                  (∑ i, (if i.val < l then ((v i r : ℤ) : ℝ) else 0)) -
                    ∑ i, (if l ≤ i.val then ((v i r : ℤ) : ℝ) else 0) := by
              intro r
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i.val < l
              · simp [hi, not_le.2 hi]
              · have hi2 : l ≤ i.val := not_lt.1 hi
                simp [hi, hi2]
            rw [hsplit r, hrcast r, sub_self]
          · simp [Prod.snd_sum, hlift_def, apply_ite Prod.snd]
        calc ∑ i, (if i.val < l then (1 : ℝ) else -1) • gen i
            = eTot (∑ i, (if i.val < l then (1 : ℝ) else -1) • lift i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [hgen_def, map_smul]
          _ = (0, ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j) := by
              rw [hsumlift]
              show (eBase.prodMap LinearMap.id)
                  (0, ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j) =
                (0, ∑ j, (if j.val < l then (1 : ℝ) else -1) * w j)
              simp
      set Nneg : PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
        PointedCone.hull ℝ (gen '' {i | l ≤ i.val}) with hNneg_def
      set Npos : PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
        PointedCone.hull ℝ (gen '' {i | i.val < l}) with hNpos_def
      set t₁ : PointedCone ℝ (K.rays c → ℝ) := Nneg.map (proj c) with ht₁_def
      set t₂ : PointedCone ℝ (K.rays c → ℝ) := Npos.map (proj c) with ht₂_def
      have hNneg_le : Nneg ≤ s₁.1 := by
        rw [hs₁_hull]
        exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))
      have hNpos_le : Npos ≤ s₁.1 := by
        rw [hs₁_hull]
        exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))
      have ht₁van : ∀ x ∈ t₁, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0 := by
        intro x hx j hj
        obtain ⟨y, hy, rfl⟩ := hx
        exact hs₁van y (hNneg_le hy) j hj
      have ht₂van : ∀ x ∈ t₂, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0 := by
        intro x hx j hj
        obtain ⟨y, hy, rfl⟩ := hx
        exact hs₁van y (hNpos_le hy) j hj
      have ht₁map : t₁.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)) = τm := by
        have hNr : Nneg.map rTot = PointedCone.hull ℝ (lift '' {i | l ≤ i.val}) := by
          rw [hNneg_def]
          simp only [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image]
          congr 2
          funext i
          exact hre (lift i)
        calc t₁.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub))
            = (Nneg.map rTot).map (proj c₀) := by
              rw [ht₁_def, PointedCone.map_map, PointedCone.map_map]
              congr 1
          _ = τm := by rw [hNr, hτm_def]
      have ht₂map : t₂.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)) = τp := by
        have hNr : Npos.map rTot = PointedCone.hull ℝ (lift '' {i | i.val < l}) := by
          rw [hNpos_def]
          simp only [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image]
          congr 2
          funext i
          exact hre (lift i)
        calc t₂.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub))
            = (Npos.map rTot).map (proj c₀) := by
              rw [ht₂_def, PointedCone.map_map, PointedCone.map_map]
              congr 1
          _ = τp := by rw [hNr, hτp_def]
      have her_base : ∀ u : K.rays c → ℝ, (∀ r : K.rays c, r.1 ∉ K.rays c₀ → u r = 0) →
          eBase (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) u) = u := by
        intro u hu
        funext r
        by_cases hr : r.1 ∈ K.rays c₀
        · simp [eBase, LinearMap.funLeft, hr]
        · simp [eBase, LinearMap.funLeft, hr, hu r hr]
      have hcontains_m : ∀ (τ : PointedCone ℝ (K.rays c₀ → ℝ))
          (t : PointedCone ℝ (K.rays c → ℝ)) (δ : PointedCone ℝ (K.rays c → ℝ)),
          (∀ x ∈ t, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x j = 0) →
          t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)) = τ →
          (containsCopy c τ δ ↔ t ≤ δ) := by
        intro τ t δ htvan htmap
        constructor
        · rintro ⟨-, h', t', ht'van, ht'map, ht'le⟩
          have ht'map' : t'.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)) = τ := ht'map
          have htmp1 : (t'.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub))).map eBase = t' := by
            ext v; constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              have h1 : eBase (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) u) = u :=
                her_base u (fun r hr => ht'van u hu r hr)
              change eBase (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) u) ∈ t'
              rw [h1]; exact hu
            · intro hv
              exact ⟨LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) v, ⟨v, hv, rfl⟩,
                her_base v (fun r hr => ht'van v hv r hr)⟩
          have htmp2 : (t.map (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub))).map eBase = t := by
            ext v; constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              have h1 : eBase (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) u) = u :=
                her_base u (fun r hr => htvan u hu r hr)
              change eBase (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) u) ∈ t
              rw [h1]; exact hu
            · intro hv
              exact ⟨LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) v, ⟨v, hv, rfl⟩,
                her_base v (fun r hr => htvan v hv r hr)⟩
          rw [ht'map'] at htmp1
          rw [htmap] at htmp2
          have ht'eq : t' = t := htmp1.symm.trans htmp2
          rwa [ht'eq] at ht'le
        · intro htδ
          exact ⟨hface, hsub, t, htvan, htmap, htδ⟩
      have hsg : s₁.1 = PointedCone.hull ℝ (Set.range gen) := by rw [hs₁_hull, Set.image_univ]
      -- `s₁` is the copy of the circuit in the cell `c`, so it determines the closed star.
      have hs₁copy : IsOrderingCircuitCopy B x c s₁.1 := by
        have hrestr : (⟨c, s₁.1, hs₁mem⟩ : B.CellCone).IsFaceRestriction yc :=
          CellCone.isFaceRestriction_iff.2 ⟨hface, hsub, hs₁van, hs₁map.symm⟩
        refine isOrderingCircuitCopy_iff.2
          ⟨(isCircuit_iff_of_isFaceRestriction hrestr).2 hs_circ, hs₁mem, hx_mem, ?_⟩
        apply CellCone.toGlobal_eq_toGlobal_iff.2
        exact Relation.EqvGen.trans _ _ _ (.rel _ _ hrestr) (.symm _ _ (.rel _ _ hxy))
      have hΨ : ∀ κ, κ ∈ (OrderingStarFan B x c).cones ↔
          ∃ Γ ∈ (B.fan c).cones, s₁.1.IsFaceOf Γ ∧ κ.IsFaceOf Γ := by
        intro κ
        rw [orderingStarFan_cones, mem_orderingStar]
        constructor
        · rintro ⟨γ, hγ, ⟨σ', hσ', h1⟩, h2⟩
          have h3 := hcopy_unique σ' ((B.fan c).mem_of_isFaceOf hγ h1) hσ'
          exact ⟨γ, hγ, h3 ▸ h1, h2⟩
        · rintro ⟨γ, hγ, h1, h2⟩
          exact ⟨γ, hγ, ⟨_, hs₁copy, h1⟩, h2⟩
      have hs_unique : ∀ s' : (B.fan c).cones,
          (∀ x ∈ s'.1, ∀ j : K.rays c, j.1 ∉ K.rays c₀ → x.1 j = 0) →
          s'.1.map rTot = scone.1 → s' = s₁ := by
        intro s' hvan hmap
        apply Subtype.ext
        have htmp : (s'.1.map rTot).map eTot = s'.1 := by
          ext v; constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [her u (hvan u hu)] using hu
          · intro hv; exact ⟨rTot v, ⟨v, hv, rfl⟩, her v (hvan v hv)⟩
        rw [hmap] at htmp
        exact htmp.symm.trans hs₁eq.symm
      -- The vertical directions in terms of the generators.
      obtain ⟨ρu, hρupos, hρuneg, hu_up⟩ : ∃ ρu : Fin k → ℝ, (∀ j, 0 < ρu j ↔ j.val < l) ∧
          (∀ j, ρu j < 0 ↔ l ≤ j.val) ∧
          ((0 : K.rays c → ℝ), (1 : ℝ)) = ∑ j, ρu j • gen j := by
        refine ⟨fun j => (∑ j, (if j.val < l then (1 : ℝ) else -1) * w j)⁻¹ *
          (if j.val < l then (1 : ℝ) else -1), fun j => ?_, fun j => ?_, ?_⟩
        · by_cases h : j.val < l
          · simp only [h, ite_true, mul_one, iff_true]; exact inv_pos.2 hHpos
          · simp only [h, ite_false, mul_neg, mul_one, iff_false, not_lt]
            linarith [inv_pos.2 hHpos]
        · by_cases h : j.val < l
          · simp only [h, ite_true, mul_one, not_le.2 h, iff_false, not_lt]
            exact (inv_pos.2 hHpos).le
          · simp only [h, ite_false, mul_neg, mul_one, not_lt.1 h, iff_true]
            linarith [inv_pos.2 hHpos]
        · simp only [mul_smul]
          rw [← Finset.smul_sum, hrel, Prod.smul_mk, smul_zero, smul_eq_mul,
            inv_mul_cancel₀ hHpos.ne']
      have hu_low : ((0 : K.rays c → ℝ), (-1 : ℝ)) = ∑ j, (-ρu j) • gen j := by
        simp only [neg_smul, Finset.sum_neg_distrib]
        rw [← hu_up]; ext <;> simp
      have hρ0 : ∀ j, ρu j ≠ 0 := by
        intro j
        rcases lt_or_ge j.val l with h | h
        · exact ((hρupos j).2 h).ne'
        · exact ((hρuneg j).2 h).ne
      have hc₁ : ∀ δ, containsCopy c τm δ ↔ ∀ j, 0 < -ρu j → (gen j).1 ∈ δ := by
        intro δ
        refine (hcontains_m τm t₁ δ ht₁van ht₁map).trans (map_fst_hull_le_iff.trans ?_)
        exact ⟨fun h j hj => h j ((hρuneg j).1 (neg_pos.1 hj)),
          fun h j hj => h j (neg_pos.2 ((hρuneg j).2 hj))⟩
      have hc₂ : ∀ δ, containsCopy c τp δ ↔ ∀ j, 0 < ρu j → (gen j).1 ∈ δ := by
        intro δ
        refine (hcontains_m τp t₂ δ ht₂van ht₂map).trans (map_fst_hull_le_iff.trans ?_)
        exact ⟨fun h j hj => h j ((hρupos j).1 hj), fun h j hj => h j ((hρupos j).2 hj)⟩
      have hposΓ : ∀ (a : Fin (m + 1)), ∀ δ ∈ ((Γ a).fan c).cones, ∀ x ∈ δ, 0 ≤ x := by
        intro a δ hδ x hx
        have h1 : x ∈ ((Γ a).fan c).support := (Fan.mem_support _).2 ⟨δ, hδ, hx⟩
        rw [(Γ a).support_eq c] at h1
        exact (PointedCone.mem_positive _ _).1 h1
      have hlow' : ∀ κ ∈ fanBoundaryCones (OrderingStarFan B x c) (0, -1),
          κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ ((Γ i.castSucc).fan c).cones := by
        intro κ hκ
        refine hlow i c ?_
        rw [orderingStarBoundary_eq]
        exact ⟨κ, hκ, rfl⟩
      have hup' : ∀ κ ∈ fanBoundaryCones (OrderingStarFan B x c) (0, 1),
          κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ ((Γ i.succ).fan c).cones := by
        intro κ hκ
        refine hup i c ?_
        rw [orderingStarBoundary_eq]
        exact ⟨κ, hκ, rfl⟩
      have hstep₁ : ∀ δ ∈ ((Γ i.castSucc).fan c).cones,
          (¬ ∃ κ ∈ fanBoundaryCones (OrderingStarFan B x c) (0, -1),
            κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = δ) → δ ∈ ((Γ i.succ).fan c).cones := by
        intro δ hδ hn
        rw [hstep i c]
        refine Or.inl ⟨hδ, fun h => hn ?_⟩
        have h1 := h.1
        rw [orderingStarBoundary_eq] at h1
        exact h1
      have hstep₂ : ∀ δ ∈ ((Γ i.succ).fan c).cones,
          (¬ ∃ κ ∈ fanBoundaryCones (OrderingStarFan B x c) (0, 1),
            κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = δ) →
          δ ∈ ((Γ i.castSucc).fan c).cones := by
        intro δ hδ hn
        rw [hstep i c] at hδ
        rcases hδ with h | h
        · exact h.1
        · rw [orderingStarBoundary_eq] at h
          exact absurd h hn
      have hneg_up : ∃ j, ρu j < 0 := ⟨⟨l, hlk⟩, (hρuneg _).2 le_rfl⟩
      have hneg_low : ∃ j, -ρu j < 0 :=
        ⟨⟨0, hl0.trans hlk⟩, neg_neg_iff_pos.2 ((hρupos _).2 hl0)⟩
      have hsides : ∀ (z : ℝ) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (ρ : Fin k → ℝ)
          (Δ : Fan (K.cellLattice c)), (z = 1 ∨ z = -1) →
          ((0 : K.rays c → ℝ), z) = ∑ j, ρ j • gen j → (∀ j, ρ j ≠ 0) → (∃ j, ρ j < 0) →
          (∀ δ ∈ Δ.cones, ∀ x ∈ δ, 0 ≤ x) →
          (∀ κ ∈ fanBoundaryCones (OrderingStarFan B x c) (0, z),
            κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈ Δ.cones) →
          (∀ δ, containsCopy c τ δ ↔ ∀ j, 0 < ρ j → (gen j).1 ∈ δ) →
          {δ ∈ Δ.cones | containsCopy c τ δ} = side c z τ := by
        intro z τ ρ Δ hz hu hρ hneg hpos hΔ hcon
        ext δ
        have h := star_side_eq (B := B) (c := c) hz hs₁mem hgen_indep hsg hu hρ hneg hΨ hpos hΔ
          (δ := δ)
        constructor
        · rintro ⟨hδ, hδc⟩
          obtain ⟨γ, hγ, ht, a, ha, has, has', he⟩ := h.1 ⟨hδ, (hcon δ).1 hδc⟩
          exact ⟨hface, hsub, s₁, hs₁van, hs₁map, γ, hγ, (hcon _).2 ht, a, ha, has, has', he⟩
        · rintro ⟨-, h', s', hvan, hmap, γ, hγ, hcγ, a, ha, has, has', he⟩
          obtain rfl := hs_unique s' hvan hmap
          exact (h.2 ⟨γ, hγ, (hcon _).1 hcγ, a, ha, has, has', he⟩).imp_right (hcon δ).2
      refine ⟨hsides (-1) τm _ _ (Or.inr rfl) hu_low (fun j => neg_ne_zero.2 (hρ0 j)) hneg_low
          (hposΓ _) hlow' hc₁,
        hsides 1 τp _ _ (Or.inl rfl) hu_up hρ0 hneg_up (hposΓ _) hup' hc₂, ?_⟩
      ext δ
      constructor
      · rintro ⟨hδ, hn⟩
        have h := star_compl_mem hs₁mem hgen_indep hsg hu_low hu_up (fun j => (neg_neg _).symm)
          hneg_low hΨ hlow' hup' hstep₁ hδ (fun h => hn ((hc₁ δ).2 h))
        exact ⟨h.1, fun h' => h.2 ((hc₂ δ).1 h')⟩
      · rintro ⟨hδ, hn⟩
        have h := star_compl_mem hs₁mem hgen_indep hsg hu_up hu_low (fun j => rfl)
          hneg_up hΨ hup' hlow' hstep₂ hδ (fun h => hn ((hc₂ δ).2 h))
        exact ⟨h.1, fun h' => h.2 ((hc₁ δ).1 h')⟩
    · have hStar0 : ∀ w : (K.rays c → ℝ) × ℝ, OrderingStarBoundary B x c w = ∅ := by
        intro z
        rw [orderingStarBoundary_eq]
        apply Set.image_eq_empty.2
        apply Set.eq_empty_of_forall_notMem
        intro γ hγ
        have hγmem := (mem_fanBoundaryCones.1 hγ).1
        rw [orderingStarFan_cones] at hγmem
        obtain ⟨-, -, ⟨σ', hσcopy, -⟩, -⟩ := mem_orderingStar.1 hγmem
        exact hface (hcopy_facele σ' ((isCircuit_iff.1 (isOrderingCircuitCopy_iff.1 hσcopy).1).1.1) hσcopy)
      refine ⟨?_, ?_, ?_⟩
      · have hempty : {δ ∈ ((Γ i.castSucc).fan c).cones | containsCopy c τm δ} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro δ hδ
          exact hface hδ.2.1
        rw [hempty]
        ext δ
        simp only [hside_def, Set.mem_ofPred_eq, hface, false_and, Set.mem_empty_iff_false]
      · have hempty : {δ ∈ ((Γ i.succ).fan c).cones | containsCopy c τp δ} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro δ hδ
          exact hface hδ.2.1
        rw [hempty]
        ext δ
        simp only [hside_def, Set.mem_ofPred_eq, hface, false_and, Set.mem_empty_iff_false]
      · rw [hstep i c, hStar0 (0, -1), hStar0 (0, 1)]
        ext δ
        have h1 : ¬ containsCopy c τm δ := fun h => hface h.1
        have h2 : ¬ containsCopy c τp δ := fun h => hface h.1
        simp only [Set.mem_sep_iff, h1, h2, and_true, Set.mem_union, Set.mem_sdiff,
          Set.mem_empty_iff_false, or_false, not_false_eq_true]
  -- A cell carrying a copy of the circuit has the minimal cell `c₀` as a face.
  have hcopy_facele' : ∀ (c : K.Cell) (s' : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (hs' : s' ∈ (B.fan c).cones), IsOrderingCircuitCopy B x c s' → K.faceLE c₀ c := by
    intro c s' hs' hcopy
    obtain ⟨-, htmem, hxmem, hteq⟩ := isOrderingCircuitCopy_iff.1 hcopy
    obtain ⟨y', ⟨hy'restr, hy'full⟩, -⟩ :=
      (⟨c, s', hs'⟩ : B.CellCone).existsUnique_isFaceRestriction_isFullySupported
    have hy'glob : y'.toGlobal = yc.toGlobal := by
      have h1 : Relation.EqvGen CellCone.IsFaceRestriction y' ⟨c, s', hs'⟩ :=
        .symm _ _ (.rel _ _ hy'restr)
      have h2 : Relation.EqvGen CellCone.IsFaceRestriction ⟨c, s', hs'⟩ xCell :=
        CellCone.toGlobal_eq_toGlobal_iff.1 hteq
      have h3 : Relation.EqvGen CellCone.IsFaceRestriction xCell yc :=
        .rel _ _ hxy
      apply CellCone.toGlobal_eq_toGlobal_iff.2
      apply Relation.EqvGen.trans _ _ _ h1
      apply Relation.EqvGen.trans _ _ _ h2
      exact h3
    have hy'eq : y' = yc :=
      (existsUnique_minimalCellCone yc.toGlobal).unique ⟨hy'glob, hy'full⟩ ⟨rfl, hy_full⟩
    subst hy'eq
    have hf := (CellCone.isFaceRestriction_iff.1 hy'restr).1
    rwa [← hc₀_def] at hf
  -- Every cell having the minimal cell `c₀` as a face carries a copy of the circuit.
  have copy_of_faceLE : ∀ c, K.faceLE c₀ c → ∃ τ, IsOrderingCircuitCopy B x c τ := by
    intro c hface
    have hsub : K.rays c₀ ⊆ K.rays c :=
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 c c₀ hface
    have himg : yc.cone ∈ (fun σ => σ.map
          ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id)) ''
        {σ | σ ∈ (B.fan c).cones ∧
          ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v.1 r = 0} := by
      rw [← B.face_compat c c₀ hsub hface]
      exact yc.mem
    obtain ⟨t, ⟨htmem, htvan⟩, htmap⟩ := himg
    have hrestr : (⟨c, t, htmem⟩ : B.CellCone).IsFaceRestriction yc :=
      CellCone.isFaceRestriction_iff.2 ⟨hface, hsub, htvan, htmap.symm⟩
    refine ⟨t, isOrderingCircuitCopy_iff.2
      ⟨(isCircuit_iff_of_isFaceRestriction hrestr).2 hs_circ, htmem, hx_mem, ?_⟩⟩
    apply CellCone.toGlobal_eq_toGlobal_iff.2
    exact Relation.EqvGen.trans _ _ _ (.rel _ _ hrestr) (.symm _ _ (.rel _ _ hxy))
  obtain ⟨Γ'', hm, hp, hm₀, hp₀, hmpos, hppos, hreg, hat1, hat2, -, -, -, -, -⟩ :=
    hmain2 (Γ i.castSucc) (Γ i.succ) (hΓ i.castSucc) (hΓ i.succ) (fun c => key c)
  exact ⟨Γ'', c₀, _, _, hm, hp, hm₀, hp₀, hmpos, hppos, hreg, hat1, hat2,
    fun c => ⟨copy_of_faceLE c, fun ⟨τ, hτ⟩ =>
      hcopy_facele' c τ (isOrderingCircuitCopy_iff.1 hτ).2.1 hτ⟩⟩

end ConeComplex.Cobordism

end HodgeAtoms


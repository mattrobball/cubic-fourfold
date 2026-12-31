module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_face_compat
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Star subdivision of a cobordism: boundary structure

The boundary step of star_preserves_cobordism needed for the cobordism fields: boundary
cones of the subdivided fans are closed under faces, and their projections are the cones
of subdivisions of K. Step (1) of the parent sketch, for the boundary fields only.
-/

public section

namespace HodgeAtoms

open Filter Topology PointedCone

universe u

theorem coord_spec_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (Γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
    (s : Set ((K.rays c → ℝ) × ℝ)) (hΓ : Γ = PointedCone.hull ℝ s)
    (x : (K.rays c → ℝ) × ℝ) (hx : x ∈ Γ),
    ∃ η : ((K.rays c → ℝ) × ℝ) →₀ ℝ, (∀ g, η g ≠ 0 → g ∈ s) ∧ (∀ g, 0 ≤ η g) ∧
      η.sum (fun m r => r • m) = x := by
  classical
  intro c Γ s hΓ x hx
  have hx' : x ∈ PointedCone.hull ℝ s := by
    rw [← hΓ]
    exact hx
  obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp hx'
  refine ⟨η, fun g hg => hηsupp (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg)),
    hηpos, hηsum⟩
theorem coord_unique_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (s : Set ((K.rays c → ℝ) × ℝ)),
    LinearIndepOn ℝ id s → ∀ (η₁ η₂ : ((K.rays c → ℝ) × ℝ) →₀ ℝ),
    (∀ g, η₁ g ≠ 0 → g ∈ s) → (∀ g, η₂ g ≠ 0 → g ∈ s) →
    η₁.sum (fun m r => r • m) = η₂.sum (fun m r => r • m) → η₁ = η₂ := by
  classical
  intro c s hsli η₁ η₂ h1 h2 hsum
  refine eq_of_sum_eq_of_linearIndepOn hsli ?_ ?_ hsum
  · exact fun w hw => h1 w (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw))
  · exact fun w hw => h2 w (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw))
private theorem coord_lin_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (s : Set ((K.rays c → ℝ) × ℝ))
    (x y : (K.rays c → ℝ) × ℝ) (ηx ηy : ((K.rays c → ℝ) × ℝ) →₀ ℝ),
    (∀ g, ηx g ≠ 0 → g ∈ s) → (∀ g, 0 ≤ ηx g) →
    ηx.sum (fun m r => r • m) = x →
    (∀ g, ηy g ≠ 0 → g ∈ s) → (∀ g, 0 ≤ ηy g) →
    ηy.sum (fun m r => r • m) = y → ∀ (t : ℝ), 0 ≤ t →
    ∃ η : ((K.rays c → ℝ) × ℝ) →₀ ℝ, (∀ g, η g ≠ 0 → g ∈ s) ∧ (∀ g, 0 ≤ η g) ∧
      η.sum (fun m r => r • m) = t • x + y := by
  classical
  intro c s x y ηx ηy hxsupp hxpos hxsum hysupp hypos hysum t ht
  refine ⟨t • ηx + ηy, ?_, ?_, ?_⟩
  · intro g hg
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hg
    by_cases hx0 : ηx g = 0
    · have hy0 : ηy g ≠ 0 := by
        rw [hx0, mul_zero, zero_add] at hg
        exact hg
      exact hysupp g hy0
    · exact hxsupp g hx0
  · intro g
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht (hxpos g)) (hypos g)
  · have h2 : (Finsupp.linearCombination ℝ id) (t • ηx + ηy) = t • x + y := by
      rw [map_add, map_smul]
      simp only [Finsupp.linearCombination_apply, id_eq]
      rw [hxsum, hysum]
    simpa [Finsupp.linearCombination_apply] using h2
theorem coord_supp_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (s t : Set ((K.rays c → ℝ) × ℝ)),
    LinearIndepOn ℝ id s → t ⊆ s → ∀ (x : (K.rays c → ℝ) × ℝ)
    (η : ((K.rays c → ℝ) × ℝ) →₀ ℝ),
    (∀ g, η g ≠ 0 → g ∈ s) → (∀ g, 0 ≤ η g) →
    η.sum (fun m r => r • m) = x → x ∈ PointedCone.hull ℝ t →
    ∀ g, η g ≠ 0 → g ∈ t := by
  classical
  intro c s t hsli hts x η hηsupp hηpos hηsum hx g hg
  obtain ⟨η', hη'supp0, -, hη'sum⟩ := mem_hull_set.mp hx
  have hη'supp : ∀ w, η' w ≠ 0 → w ∈ s := fun w hw =>
    hts (hη'supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw)))
  have hηeq : η = η' :=
    coord_unique_aux c s hsli η η' hηsupp hη'supp (by rw [hηsum, hη'sum])
  rw [hηeq] at hg
  exact hη'supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
theorem ri_iff_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (Γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
    (s : Set ((K.rays c → ℝ) × ℝ)), LinearIndepOn ℝ id s →
    Γ = PointedCone.hull ℝ s → ∀ (x : (K.rays c → ℝ) × ℝ)
    (η : ((K.rays c → ℝ) × ℝ) →₀ ℝ),
    (∀ g, η g ≠ 0 → g ∈ s) → (∀ g, 0 ≤ η g) →
    η.sum (fun m r => r • m) = x →
    ((∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf Γ → τ ≠ Γ → x ∉ τ) ↔
      ∀ g ∈ s, 0 < η g) := by
  classical
  intro c Γ s hsli hΓ x η hηsupp hηpos hηsum
  constructor
  · intro hri g hg
    by_contra hnotpos
    have hηg : η g = 0 := le_antisymm (le_of_not_gt hnotpos) (hηpos g)
    have hxmem : x ∈ PointedCone.hull ℝ (s \ {g}) := by
      rw [mem_hull_set]
      refine ⟨η, ?_, hηpos, hηsum⟩
      intro w hw
      have hwne : η w ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
      have hws : w ∈ s := hηsupp w hwne
      refine ⟨hws, ?_⟩
      rw [Set.mem_singleton_iff]
      intro hweq
      exact hwne (hweq ▸ hηg)
    have hface : (PointedCone.hull ℝ (s \ {g})).IsFaceOf Γ := by
      rw [hΓ]
      exact isFaceOf_hull_of_subset hsli Set.diff_subset
    have hne : PointedCone.hull ℝ (s \ {g}) ≠ Γ := by
      intro heq
      have hgΓ : g ∈ Γ := by
        rw [hΓ]
        exact subset_hull hg
      have hgmem : g ∈ PointedCone.hull ℝ (s \ {g}) := by
        rw [heq]
        exact hgΓ
      obtain ⟨η', hη'supp0, -, hη'sum⟩ := mem_hull_set.mp hgmem
      have hsingle : Finsupp.single g (1 : ℝ) = η' := by
        apply coord_unique_aux c s hsli
        · intro w hw
          rw [Finsupp.single_apply] at hw
          by_cases hgw : g = w
          · exact hgw.symm ▸ hg
          · rw [if_neg hgw] at hw
            exact (hw rfl).elim
        · intro w hw
          exact (hη'supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw))).1
        · rw [Finsupp.sum_single_index (by simp), one_smul, hη'sum]
      have hcoord := congrFun (congrArg DFunLike.coe hsingle) g
      rw [Finsupp.single_eq_same] at hcoord
      have hη'g : η' g = 0 := Finsupp.notMem_support_iff.mp
        (fun hw => (hη'supp0 (Finset.mem_coe.mpr hw)).2 (Set.mem_singleton g))
      rw [hη'g] at hcoord
      exact one_ne_zero hcoord
    exact hri _ hface hne hxmem
  · intro hpos τ hτface hτne hxτ
    have hτeq : τ = PointedCone.hull ℝ (s ∩ ↑τ) :=
      hτface.eq_hull_inter_of_eq_hull hΓ
    have hxτ' : x ∈ PointedCone.hull ℝ (s ∩ ↑τ) := hτeq ▸ hxτ
    obtain ⟨η', hη'supp0, -, hη'sum⟩ := mem_hull_set.mp hxτ'
    have hηeq : η = η' := coord_unique_aux c s hsli η η' hηsupp
      (fun w hw => (hη'supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw))).1)
      (by rw [hηsum, hη'sum])
    obtain ⟨g, hgs, hgτ⟩ : ∃ g ∈ s, g ∉ τ := by
      by_contra hcon
      push_neg at hcon
      apply hτne
      apply le_antisymm hτface.le
      rw [hΓ, hτeq]
      exact Submodule.span_le.mpr (fun w hw => subset_hull ⟨hw, hcon w hw⟩)
    have hηg : η g = 0 := by
      rw [hηeq]
      exact Finsupp.notMem_support_iff.mp
        (fun hw => hgτ ((hη'supp0 (Finset.mem_coe.mpr hw)).2))
    exact absurd hηg (ne_of_gt (hpos g hgs))
private theorem σexists_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (s : Finset ((K.rays c → ℝ) × ℝ))
    (f g : ((K.rays c → ℝ) × ℝ) → ℝ),
    (∀ x ∈ s, 0 < f x) → (∀ x ∈ s, 0 ≤ g x) →
    ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ s, σ * g x < f x := by
  classical
  intro c s f g hf hg
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨1, one_pos, by simp⟩
  · set R := s.image (fun x => f x / (g x + 1)) with hRdef
    have hRne : R.Nonempty := Finset.image_nonempty.mpr hsne
    set m := R.min' hRne with hmdef
    have hmpos : 0 < m := by
      have hmR : m ∈ R := Finset.min'_mem R hRne
      rw [hRdef] at hmR
      obtain ⟨x, hx, hmx⟩ := Finset.mem_image.mp hmR
      rw [← hmx]
      exact div_pos (hf x hx) (by linarith [hg x hx])
    refine ⟨m / 2, by linarith [hmpos], fun x hx => ?_⟩
    have hmle : m ≤ f x / (g x + 1) := by
      apply Finset.min'_le
      rw [hRdef]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hgx1 : (0 : ℝ) < g x + 1 := by linarith [hg x hx]
    have hlt : (f x / (g x + 1)) * (g x) < f x := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hgx1]
      exact mul_lt_mul_of_pos_left (by linarith [hg x hx]) (hf x hx)
    calc (m / 2) * (g x) ≤ ((f x / (g x + 1)) * (g x)) / 2 := by
          have hle2 := mul_le_mul_of_nonneg_right hmle (hg x hx)
          linarith [hle2]
      _ < f x := by linarith [hlt, hf x hx]
private theorem combo_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (σ : ℝ) (hσ : 0 < σ)
    (y0 x : (K.rays c → ℝ) × ℝ),
    (1 / (1 + σ)) • ((1 + σ) • y0 - σ • x) + (1 - 1 / (1 + σ)) • x = y0 := by
  classical
  intro c σ hσ y0 x
  have hσ1 : (0 : ℝ) < 1 + σ := by linarith
  have h1 : (1 / (1 + σ)) * (1 + σ) = 1 := one_div_mul_cancel hσ1.ne'
  have h3 : (1 / (1 + σ)) * σ + 1 / (1 + σ) = 1 := by
    field_simp
    ring
  have h2 : (1 - 1 / (1 + σ)) - (1 / (1 + σ)) * σ = 0 := by linarith [h3]
  calc (1 / (1 + σ)) • ((1 + σ) • y0 - σ • x) + (1 - 1 / (1 + σ)) • x
      = ((1 / (1 + σ)) * (1 + σ)) • y0 +
          ((1 - 1 / (1 + σ)) - (1 / (1 + σ)) * σ) • x := by
        rw [smul_sub, smul_smul, smul_smul]
        module
    _ = y0 := by rw [h1, h2]; simp
private theorem conc_min_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (Γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
    (s : Set ((K.rays c → ℝ) × ℝ)) (hsfin : s.Finite)
    (hsli : LinearIndepOn ℝ id s) (hΓ : Γ = PointedCone.hull ℝ s)
    (φ : ((K.rays c → ℝ) × ℝ) → ℝ),
    (∀ x ∈ Γ, ∀ y ∈ Γ, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      θ * φ x + (1 - θ) * φ y ≤ φ (θ • x + (1 - θ) • y)) →
    (∀ x ∈ Γ, 0 ≤ φ x) →
    ∀ (y0 : (K.rays c → ℝ) × ℝ), y0 ∈ Γ →
    (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf Γ → τ ≠ Γ → y0 ∉ τ) →
    φ y0 = 0 →
    ∀ (x : (K.rays c → ℝ) × ℝ), x ∈ Γ →
    (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf Γ → τ ≠ Γ → x ∉ τ) →
    φ x = 0 := by
  classical
  intro c Γ s hsfin hsli hΓ φ hφconc hφnn y0 hy0Γ hy0ri hy0φ x hxΓ hxri
  rcases s.eq_empty_or_nonempty with hs0 | hsne
  · have hmem0 : ∀ {z : (K.rays c → ℝ) × ℝ}, z ∈ Γ → z = 0 := by
      intro z hzΓ
      have hz : z ∈ PointedCone.hull ℝ s := by
        rw [← hΓ]
        exact hzΓ
      obtain ⟨η, hηsupp, -, hηsum⟩ := mem_hull_set.mp hz
      have hη0 : η = 0 := by
        ext g
        simp only [Finsupp.zero_apply]
        by_contra hg0
        have hgs : g ∈ s :=
          hηsupp (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg0))
        rw [hs0] at hgs
        exact Set.notMem_empty g hgs
      rw [← hηsum, hη0]
      simp
    exact (congrArg φ ((hmem0 hxΓ).trans (hmem0 hy0Γ).symm)).trans hy0φ
  · haveI : Fintype s := hsfin.fintype
    obtain ⟨η0, hη0supp, hη0pos, hη0sum⟩ := coord_spec_aux c Γ s hΓ y0 hy0Γ
    obtain ⟨ηx, hηxsupp, hηxpos, hηxsum⟩ := coord_spec_aux c Γ s hΓ x hxΓ
    have hη0pos' : ∀ g ∈ s, 0 < η0 g :=
      (ri_iff_aux c Γ s hsli hΓ y0 η0 hη0supp hη0pos hη0sum).mp hy0ri
    obtain ⟨σ, hσpos, hσlt⟩ := σexists_aux c s.toFinset η0 ηx
      (fun g hg => hη0pos' g (Set.mem_toFinset.mp hg))
      (fun g hg => hηxpos g)
    set η' := (1 + σ) • η0 - σ • ηx with hη'def
    set x' := (1 + σ) • y0 - σ • x with hx'def
    have hη'val : ∀ g, η' g = (1 + σ) * η0 g - σ * ηx g := by
      intro g
      rw [hη'def]
      simp [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have hη0eq : ∀ g ∉ s, η0 g = 0 := fun g hg =>
      by_contra fun h0 => hg (hη0supp g h0)
    have hηxeq : ∀ g ∉ s, ηx g = 0 := fun g hg =>
      by_contra fun h0 => hg (hηxsupp g h0)
    have hη'supp : ∀ g, η' g ≠ 0 → g ∈ s := by
      intro g hg
      by_contra hgs
      rw [hη'val, hη0eq g hgs, hηxeq g hgs] at hg
      simp at hg
    have hη'pos : ∀ g, 0 ≤ η' g := by
      intro g
      by_cases hg : g ∈ s
      · rw [hη'val]
        have h1 := hσlt g (Set.mem_toFinset.mpr hg)
        have h2 := mul_nonneg hσpos.le (hη0pos g)
        nlinarith [h1, h2]
      · rw [hη'val, hη0eq g hg, hηxeq g hg]
        simp
    have hη'sum : η'.sum (fun m r => r • m) = x' := by
      have h2 : (Finsupp.linearCombination ℝ id) η' = x' := by
        rw [hη'def, hx'def, map_sub, map_smul, map_smul]
        simp only [Finsupp.linearCombination_apply, id_eq]
        rw [hη0sum, hηxsum]
      simpa [Finsupp.linearCombination_apply] using h2
    have hx'Γ : x' ∈ Γ := by
      rw [hΓ]
      exact mem_hull_set.mpr ⟨η',
        fun g hg => hη'supp g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)),
        hη'pos, hη'sum⟩
    have hx'ri : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        τ.IsFaceOf Γ → τ ≠ Γ → x' ∉ τ := by
      apply (ri_iff_aux c Γ s hsli hΓ x' η' hη'supp hη'pos hη'sum).mpr
      intro g hg
      rw [hη'val]
      have h1 := hσlt g (Set.mem_toFinset.mpr hg)
      have h2 := mul_pos hσpos (hη0pos' g hg)
      nlinarith [h1, h2]
    have hθIcc : (1 : ℝ) / (1 + σ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg zero_le_one (by linarith [hσpos.le]), ?_⟩
      rw [div_le_one (by linarith [hσpos.le] : (0 : ℝ) < 1 + σ)]
      linarith [hσpos.le]
    have hθlt1 : (1 : ℝ) / (1 + σ) < 1 := by
      rw [div_lt_one (by linarith [hσpos.le] : (0 : ℝ) < 1 + σ)]
      linarith [hσpos]
    have combo_aux_y0 : (1 / (1 + σ)) • x' + (1 - 1 / (1 + σ)) • x = y0 := by
      rw [hx'def]
      exact combo_aux c σ hσpos y0 x
    have hconc := hφconc x' hx'Γ x hxΓ (1 / (1 + σ)) hθIcc
    rw [combo_aux_y0, hy0φ] at hconc
    have hθnn : (0 : ℝ) ≤ (1 / (1 + σ)) * φ x' :=
      mul_nonneg hθIcc.1 (hφnn x' hx'Γ)
    have hle : (1 - 1 / (1 + σ)) * φ x ≤ 0 := by linarith [hconc, hθnn]
    rcases mul_nonpos_iff.mp hle with h | h
    · linarith [h.2, hφnn x hxΓ]
    · linarith [h.1, hθlt1]

private theorem fiber_bot_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (c : K.Cell) (x : (K.rays c → ℝ) × ℝ),
    x ∈ (B.fan c).support →
    (∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • (0, -1) ∉ (B.fan c).support) →
    ∀ (A Bd : ℝ), {t | (x.1, t) ∈ (B.fan c).support} = Set.Icc A Bd → x.2 = A := by
  classical
  intro c x hxS hvis A Bd hfib
  have hxIcc : x.2 ∈ Set.Icc A Bd := by
    have h : x.2 ∈ {t | (x.1, t) ∈ (B.fan c).support} := hxS
    rwa [hfib] at h
  refine le_antisymm ?_ hxIcc.1
  by_contra hlt
  have hAlt : A < x.2 := lt_of_not_ge hlt
  obtain ⟨δ, hδpos, hδP⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hvis)
  set ε := (min δ (x.2 - A)) / 2 with hεdef
  have hεpos : 0 < ε := by
    have h1 : (0 : ℝ) < min δ (x.2 - A) := lt_min hδpos (by linarith [hAlt])
    linarith [h1]
  have hεltδ : ε < δ := by
    have h1 := min_le_left δ (x.2 - A)
    linarith [h1, hδpos]
  have hεltA : ε < x.2 - A := by
    have h1 := min_le_right δ (x.2 - A)
    linarith [h1, show (0 : ℝ) < x.2 - A by linarith [hAlt]]
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    exact hεltδ
  have hpoint : x + ε • (0, -1) = (x.1, x.2 - ε) := by
    ext <;> simp [smul_eq_mul] <;> ring
  have hmem : (x.1, x.2 - ε) ∈ (B.fan c).support := by
    have h : x.2 - ε ∈ {t | (x.1, t) ∈ (B.fan c).support} := by
      rw [hfib]
      exact ⟨by linarith [hεltA], by linarith [hxIcc.2, hεpos]⟩
    exact h
  have hmem2 : x + ε • (0, -1) ∈ (B.fan c).support := hpoint.symm ▸ hmem
  exact hδP hdist hεpos hmem2
private theorem fiber_top_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (c : K.Cell) (x : (K.rays c → ℝ) × ℝ),
    x ∈ (B.fan c).support →
    (∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • (0, 1) ∉ (B.fan c).support) →
    ∀ (A Bd : ℝ), {t | (x.1, t) ∈ (B.fan c).support} = Set.Icc A Bd → x.2 = Bd := by
  classical
  intro c x hxS hvis A Bd hfib
  have hxIcc : x.2 ∈ Set.Icc A Bd := by
    have h : x.2 ∈ {t | (x.1, t) ∈ (B.fan c).support} := hxS
    rwa [hfib] at h
  apply le_antisymm hxIcc.2
  by_contra hlt
  have hltBd : x.2 < Bd := lt_of_not_ge hlt
  obtain ⟨δ, hδpos, hδP⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hvis)
  set ε := (min δ (Bd - x.2)) / 2 with hεdef
  have hεpos : 0 < ε := by
    have h1 : (0 : ℝ) < min δ (Bd - x.2) := lt_min hδpos (by linarith [hltBd])
    linarith [h1]
  have hεltδ : ε < δ := by
    have h1 := min_le_left δ (Bd - x.2)
    linarith [h1, hδpos]
  have hεltBd : ε < Bd - x.2 := by
    have h1 := min_le_right δ (Bd - x.2)
    linarith [h1, show (0 : ℝ) < Bd - x.2 by linarith [hltBd]]
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    exact hεltδ
  have hpoint : x + ε • (0, 1) = (x.1, x.2 + ε) := by
    ext <;> simp [smul_eq_mul]
  have hmem : (x.1, x.2 + ε) ∈ (B.fan c).support := by
    have h : x.2 + ε ∈ {t | (x.1, t) ∈ (B.fan c).support} := by
      rw [hfib]
      exact ⟨by linarith [hxIcc.1, hεpos], by linarith [hεltBd]⟩
    exact h
  have hmem2 : x + ε • (0, 1) ∈ (B.fan c).support := hpoint.symm ▸ hmem
  exact hδP hdist hεpos hmem2

theorem closed_hull_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (c : K.Cell) (s : Set ((K.rays c → ℝ) × ℝ)), s.Finite →
    IsClosed ((PointedCone.hull ℝ s) : Set ((K.rays c → ℝ) × ℝ)) := by
  classical
  intro c s hs
  haveI : Fintype s := hs.fintype
  have hcarath : ∀ x ∈ PointedCone.hull ℝ s,
      ∃ t ⊆ s, LinearIndepOn ℝ id t ∧ x ∈ PointedCone.hull ℝ t := by
    intro x hx
    set P := s.toFinset.powerset.filter
      (fun t : Finset ((K.rays c → ℝ) × ℝ) =>
        x ∈ PointedCone.hull ℝ (t : Set ((K.rays c → ℝ) × ℝ))) with hPdef
    have hPne : P.Nonempty := by
      refine ⟨s.toFinset, ?_⟩
      rw [hPdef, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩
      rwa [Set.coe_toFinset]
    obtain ⟨t, htP, htmin⟩ := P.exists_min_image Finset.card hPne
    rw [hPdef, Finset.mem_filter] at htP
    obtain ⟨htsub, hxt⟩ := htP
    have hts : (t : Set ((K.rays c → ℝ) × ℝ)) ⊆ s := by
      intro w hw
      have hw2 : w ∈ t := Finset.mem_coe.mp hw
      exact Set.mem_toFinset.mp (Finset.mem_powerset.mp htsub hw2)
    refine ⟨(t : Set _), hts, ?_, hxt⟩
    by_contra hdep
    rw [linearIndepOn_iff] at hdep
    push_neg at hdep
    obtain ⟨η, hηsupp0, hηpos, hηsum⟩ := mem_hull_set.mp hxt
    have hηsupp : ∀ g, η g ≠ 0 → g ∈ (t : Set ((K.rays c → ℝ) × ℝ)) := fun g hg =>
      hηsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
    obtain ⟨l, hlsup, hllc, hlne⟩ := hdep
    have hlsupp : ∀ g, l g ≠ 0 → g ∈ (t : Set ((K.rays c → ℝ) × ℝ)) := by
      rw [Finsupp.mem_supported] at hlsup
      exact fun g hg => hlsup (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
    have hadj : ∀ (l' : ((K.rays c → ℝ) × ℝ) →₀ ℝ),
        (∀ g, l' g ≠ 0 → g ∈ (t : Set ((K.rays c → ℝ) × ℝ))) →
        (Finsupp.linearCombination ℝ id) l' = 0 →
        (∃ g0, 0 < l' g0) → False := by
      intro l' hl'supp hl'lc ⟨g0, hg0pos⟩
      set T := t.filter (fun g => 0 < l' g) with hTdef
      have hTne : T.Nonempty := by
        refine ⟨g0, Finset.mem_filter.mpr ⟨?_, hg0pos⟩⟩
        exact Finset.mem_coe.mp (hl'supp g0 (ne_of_gt hg0pos))
      obtain ⟨gstar, hgstarT, hgstarmin⟩ := T.exists_min_image (fun g => η g / l' g) hTne
      rw [hTdef, Finset.mem_filter] at hgstarT
      obtain ⟨hgstart, hgstarpos⟩ := hgstarT
      set lam := η gstar / l' gstar with hlamdef
      have hlamnn : 0 ≤ lam := div_nonneg (hηpos gstar) hgstarpos.le
      set η' := η - lam • l' with hη'def
      have hη'val : ∀ g, η' g = η g - lam * l' g := by
        intro g
        rw [hη'def]
        simp [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hη'pos : ∀ g, 0 ≤ η' g := by
        intro g
        rw [hη'val]
        by_cases hlg : 0 < l' g
        · by_cases hgt : g ∈ t
          · have hgT : g ∈ T := by
              rw [hTdef, Finset.mem_filter]
              exact ⟨hgt, hlg⟩
            have hle : lam ≤ η g / l' g := hgstarmin g hgT
            have h2 : lam * l' g ≤ η g := (le_div_iff₀ hlg).mp hle
            linarith [h2]
          · have hηg : η g = 0 := by
              by_contra h0
              exact hgt (Finset.mem_coe.mp (hηsupp g h0))
            have hlg0 : l' g = 0 := by
              by_contra h0
              exact hgt (Finset.mem_coe.mp (hl'supp g h0))
            rw [hηg, hlg0]
            simp
        · have h2 : lam * l' g ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlamnn (le_of_not_gt hlg)
          linarith [hηpos g, h2]
      have hη'sum : η'.sum (fun m r => r • m) = x := by
        have hηlc : (Finsupp.linearCombination ℝ id) η = x := by
          simpa [Finsupp.linearCombination_apply] using hηsum
        have h2 : (Finsupp.linearCombination ℝ id) η' = x := by
          rw [hη'def, map_sub, map_smul, hl'lc, hηlc]
          simp
        simpa [Finsupp.linearCombination_apply] using h2
      have hη'gstar : η' gstar = 0 := by
        rw [hη'val, hlamdef, div_mul_cancel₀ _ hgstarpos.ne']
        simp
      set t' := η'.support with ht'def
      have ht'subt : t' ⊆ t := by
        intro g hg
        rw [ht'def] at hg
        have hg2 : η' g ≠ 0 := Finsupp.mem_support_iff.mp hg
        rw [hη'val] at hg2
        by_cases hηg : η g = 0
        · have hl'g : l' g ≠ 0 := by
            intro h0
            rw [hηg, h0] at hg2
            simp at hg2
          exact Finset.mem_coe.mp (hl'supp g hl'g)
        · exact Finset.mem_coe.mp (hηsupp g hηg)
      have ht'P : t' ∈ P := by
        rw [hPdef, Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro g hg
          exact Set.mem_toFinset.mpr (hts (Finset.mem_coe.mpr (ht'subt hg)))
        · exact mem_hull_set.mpr ⟨η', fun g hg => hg, hη'pos, hη'sum⟩
      have hcard : t'.card < t.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨ht'subt, fun heq => ?_⟩
        have hg1 : gstar ∈ t' := heq.symm ▸ hgstart
        rw [ht'def] at hg1
        exact Finsupp.notMem_support_iff.mpr hη'gstar hg1
      exact absurd (htmin t' ht'P) (not_le.mpr hcard)
    obtain ⟨g0, hg0ne⟩ : ∃ g0, l g0 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hlne (Finsupp.ext hcon)
    rcases lt_or_gt_of_ne hg0ne with hneg | hpos
    · exact hadj (-l) (fun g hg => hlsupp g (by simpa using hg))
        (by rw [map_neg, hllc, neg_zero])
        ⟨g0, by simpa using neg_pos.mpr hneg⟩
    · exact hadj l hlsupp hllc ⟨g0, hpos⟩
  have hclosed_indep : ∀ (t : Set ((K.rays c → ℝ) × ℝ)), t.Finite →
      LinearIndepOn ℝ id t →
      IsClosed ((PointedCone.hull ℝ t) : Set ((K.rays c → ℝ) × ℝ)) := by
    intro t htfin htli
    haveI : Fintype t := htfin.fintype
    set L : (↥t → ℝ) →ₗ[ℝ] ((K.rays c → ℝ) × ℝ) :=
      (Finsupp.linearCombination ℝ ((↑) : ↥t → ((K.rays c → ℝ) × ℝ))).comp
        (Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm.toLinearMap with hLdef
    have hsymm : ∀ (α : ↥t → ℝ) (a : ↥t),
        (Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α a = α a := by
      intro α a
      simp [Finsupp.linearEquivFunOnFinite]
    have hLapply : ∀ α : ↥t → ℝ, L α = ∑ a, α a • (a : ((K.rays c → ℝ) × ℝ)) := by
      intro α
      show (Finsupp.linearCombination ℝ ((↑) : ↥t → ((K.rays c → ℝ) × ℝ)))
          ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α) = _
      rw [Finsupp.linearCombination_apply]
      show (∑ a ∈ ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α).support,
          ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α) a • (a : ((K.rays c → ℝ) × ℝ))) = _
      calc (∑ a ∈ ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α).support,
            ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α) a • (a : ((K.rays c → ℝ) × ℝ)))
          = ∑ a ∈ ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α).support,
              α a • (a : ((K.rays c → ℝ) × ℝ)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hsymm]
        _ = ∑ a, α a • (a : ((K.rays c → ℝ) × ℝ)) := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro a _ ha
            rw [← hsymm α a, Finsupp.notMem_support_iff.mp ha, zero_smul]
    have hLker : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro α hα
      have hv := htli.linearIndependent
      funext a
      have h0 := (linearIndependent_iff'.mp hv) Finset.univ α
        (by rw [hLapply] at hα; simpa using hα) a (Finset.mem_univ a)
      simp [h0]
    have hLemb : IsClosedEmbedding L :=
      LinearMap.isClosedEmbedding_of_injective hLker
    have horth : IsClosed {α : ↥t → ℝ | ∀ a, 0 ≤ α a} := by
      have heq : {α : ↥t → ℝ | ∀ a, 0 ≤ α a} = ⋂ a, {α : ↥t → ℝ | 0 ≤ α a} := by
        ext α
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [heq]
      exact isClosed_iInter fun a => isClosed_Ici.preimage (continuous_apply a)
    have himage : IsClosed (L '' {α : ↥t → ℝ | ∀ a, 0 ≤ α a}) :=
      hLemb.isClosedMap _ horth
    have hLimage_eq : L '' {α : ↥t → ℝ | ∀ a, 0 ≤ α a} =
        ((PointedCone.hull ℝ t) : Set ((K.rays c → ℝ) × ℝ)) := by
      ext x
      constructor
      · rintro ⟨α, hαnn, rfl⟩
        obtain ⟨η, hηsupp, hηpos, hηsum⟩ :
            ∃ η : ((K.rays c → ℝ) × ℝ) →₀ ℝ, (∀ g, η g ≠ 0 → g ∈ t) ∧ (∀ g, 0 ≤ η g) ∧
              η.sum (fun m r => r • m) = ∑ a, α a • (a : ((K.rays c → ℝ) × ℝ)) := by
          refine ⟨(Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α |>.mapDomain Subtype.val,
            ?_, ?_, ?_⟩
          · intro w hw
            rw [Finsupp.mapDomain_apply] at hw
            by_contra hwt
            apply hw
            apply Finset.sum_eq_zero
            intro a ha
            by_cases heq : (a : ((K.rays c → ℝ) × ℝ)) = w
            · exact (hwt (heq ▸ a.2)).elim
            · show (Finsupp.single (a : ((K.rays c → ℝ) × ℝ))
                  (((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α) a)) w = 0
              rw [Finsupp.single_apply, if_neg heq]
          · intro w
            rw [Finsupp.mapDomain_apply]
            apply Finset.sum_nonneg
            intro a _
            rw [hsymm]
            simp only [Finsupp.single_apply]
            split_ifs
            · exact hαnn a
            · exact le_refl 0
          · rw [Finsupp.sum_mapDomain_index]
            · show (∑ a ∈ ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α).support,
                  ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α) a •
                    (a : ((K.rays c → ℝ) × ℝ))) = _
              calc (∑ a ∈ ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α).support,
                    ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α) a •
                      (a : ((K.rays c → ℝ) × ℝ)))
                  = ∑ a ∈ ((Finsupp.linearEquivFunOnFinite ℝ ℝ ↥t).symm α).support,
                      α a • (a : ((K.rays c → ℝ) × ℝ)) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    rw [hsymm]
                _ = ∑ a, α a • (a : ((K.rays c → ℝ) × ℝ)) := by
                    apply Finset.sum_subset (Finset.subset_univ _)
                    intro a _ ha
                    rw [← hsymm α a, Finsupp.notMem_support_iff.mp ha, zero_smul]
            · intro a
              simp
            · intro a b₁ b₂
              simp [add_smul]
        rw [hLapply]
        exact mem_hull_set.mpr ⟨η, fun g hg =>
          hηsupp g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)), hηpos, hηsum⟩
      · intro hx
        obtain ⟨η, hηsupp0, hηpos, hηsum⟩ := mem_hull_set.mp hx
        have hηsupp : ∀ g, η g ≠ 0 → g ∈ t := fun g hg =>
          hηsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
        refine ⟨fun a => η (a : ((K.rays c → ℝ) × ℝ)), fun a => hηpos _, ?_⟩
        rw [hLapply]
        have hsum1 : (∑ a : ↥t, η (a : ((K.rays c → ℝ) × ℝ)) • (a : ((K.rays c → ℝ) × ℝ))) =
            ∑ a ∈ Finset.univ.filter (fun a : ↥t => (a : ((K.rays c → ℝ) × ℝ)) ∈ η.support),
              η (a : ((K.rays c → ℝ) × ℝ)) • (a : ((K.rays c → ℝ) × ℝ)) := by
          refine Eq.symm ?_
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro a _ ha
          have ha2 : (a : ((K.rays c → ℝ) × ℝ)) ∉ η.support := by
            intro hmem
            exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmem⟩)
          have h2 : η (a : ((K.rays c → ℝ) × ℝ)) = 0 :=
            Finsupp.notMem_support_iff.mp ha2
          rw [h2, zero_smul]
        rw [hsum1, ← hηsum]
        show (∑ a ∈ Finset.univ.filter (fun a : ↥t => (a : ((K.rays c → ℝ) × ℝ)) ∈ η.support),
            η (a : ((K.rays c → ℝ) × ℝ)) • (a : ((K.rays c → ℝ) × ℝ))) =
          ∑ w ∈ η.support, η w • w
        have hfin : (Finset.univ.filter (fun a : ↥t => (a : ((K.rays c → ℝ) × ℝ)) ∈ η.support)).image
            Subtype.val = η.support := by
          ext w
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ha
          · intro hw
            exact ⟨⟨w, hηsupp w (Finsupp.mem_support_iff.mp hw)⟩, hw, rfl⟩
        have hsumim : (∑ a ∈ Finset.univ.filter
              (fun a : ↥t => (a : ((K.rays c → ℝ) × ℝ)) ∈ η.support),
              η (a : ((K.rays c → ℝ) × ℝ)) • (a : ((K.rays c → ℝ) × ℝ))) =
            ∑ w ∈ (Finset.univ.filter
              (fun a : ↥t => (a : ((K.rays c → ℝ) × ℝ)) ∈ η.support)).image Subtype.val,
              η w • w :=
          (Finset.sum_image (f := fun w : ((K.rays c → ℝ) × ℝ) => η w • w)
            (fun a _ b _ hab => Subtype.ext hab)).symm
        rw [hfin] at hsumim
        exact hsumim
    rwa [hLimage_eq] at himage
  have hPfin : {t : Set ((K.rays c → ℝ) × ℝ) | t ⊆ s ∧ LinearIndepOn ℝ id t}.Finite :=
    hs.powerset.subset (fun t ht => ht.1)
  have heq : ((PointedCone.hull ℝ s) : Set ((K.rays c → ℝ) × ℝ)) =
      ⋃ t ∈ {t : Set ((K.rays c → ℝ) × ℝ) | t ⊆ s ∧ LinearIndepOn ℝ id t},
        ((PointedCone.hull ℝ t) : Set ((K.rays c → ℝ) × ℝ)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨t, hts, htli, hxt⟩ := hcarath x hx
      exact ⟨t, ⟨hts, htli⟩, hxt⟩
    · rintro ⟨t, ⟨hts, htli⟩, hxt⟩
      exact Submodule.span_mono hts hxt
  rw [heq]
  exact hPfin.isClosed_biUnion (fun t ht => hclosed_indep t (hs.subset ht.1) ht.2)

theorem ρE_aux {K : ConeComplex.{u}} : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c)
    (z : (K.rays d → ℝ) × ℝ),
    ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
      (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) z) = z := by
  intro d c h z
  refine Prod.ext (funext fun r => ?_) rfl
  simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
    Function.ExtendByZero.linearMap_apply, LinearMap.funLeft_apply]
  exact (Set.inclusion_injective h).extend_apply z.1 0 r

theorem Eρ_aux {K : ConeComplex.{u}} : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c)
    (z : (K.rays c → ℝ) × ℝ),
    (∀ r : K.rays c, r.1 ∉ K.rays d → z.1 r = 0) →
    ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)
      (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z) = z := by
  intro d c h z hzH
  refine Prod.ext (funext fun r => ?_) rfl
  by_cases hr : r.1 ∈ K.rays d
  · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays d, Set.inclusion h r₀ = r :=
      ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
    rw [← hr₀]
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
      Function.ExtendByZero.linearMap_apply]
    rw [Function.Injective.extend_apply (Set.inclusion_injective h)]
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.funLeft_apply]
  · have hnot : ¬ ∃ r₀ : K.rays d, Set.inclusion h r₀ = r := by
      rintro ⟨r₀, hr₀⟩
      apply hr
      have hval : r₀.1 = r.1 := congrArg Subtype.val hr₀
      rw [← hval]
      exact r₀.2
    have h0 : (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)
        (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z)).1 r = 0 := by
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        Function.ExtendByZero.linearMap_apply]
      simp [hnot]
    rw [h0, hzH r hr]

theorem coord_sum_aux {K : ConeComplex.{u}} : ∀ (c : K.Cell) (η : ((K.rays c → ℝ) × ℝ) →₀ ℝ) (r : K.rays c),
    (η.sum fun m s => s • m).1 r = ∑ y ∈ η.support, η y * y.1 r := by
  intro c η r
  simp [Finsupp.sum, Finset.sum_apply, smul_eq_mul, Prod.fst_sum]

theorem πnn_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (c : K.Cell) (x : (K.rays c → ℝ) × ℝ),
    x ∈ (B.fan c).support → 0 ≤ x.1 := by
  intro c x hx
  have hmem : x.1 ∈ (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) := by
    rw [← B.image_support c]
    exact ⟨x, hx, rfl⟩
  exact (PointedCone.mem_positive ℝ _).mp hmem

theorem gen_nonneg_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (c : K.Cell) (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
    κ ∈ (B.fan c).cones → ∀ w ∈ κ, ∀ r : K.rays c, 0 ≤ w.1 r := by
  intro c κ hκ w hw r
  have hwsupp : w ∈ (B.fan c).support :=
    (B.fan c).mem_support.mpr ⟨κ, hκ, hw⟩
  have hmem : w.1 ∈ (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) := by
    rw [← B.image_support c]
    exact ⟨w, hwsupp, rfl⟩
  exact Pi.le_def.mp ((PointedCone.mem_positive ℝ _).mp hmem) r

theorem suppE_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
    ∀ z₀ ∈ (B.fan d).support,
    (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id) z₀) ∈ (B.fan c).support := by
  intro d c h hc z₀ hz₀
  obtain ⟨κ₀, hκ₀, hz₀κ₀⟩ := (B.fan d).mem_support.mp hz₀
  have hfc := B.face_compat c d h hc
  rw [hfc] at hκ₀
  obtain ⟨κ, ⟨hκ, hκsupp⟩, rfl⟩ := hκ₀
  obtain ⟨z, hzκ, hzρ⟩ := PointedCone.mem_map.mp hz₀κ₀
  refine (B.fan c).mem_support.mpr ⟨κ, hκ, ?_⟩
  have hEρz := Eρ_aux d c h z (hκsupp z hzκ)
  rw [← hzρ, hEρz]
  exact hzκ

theorem suppH_aux {K : ConeComplex.{u}} (B : K.Cobordism) : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
    ∀ z ∈ (B.fan c).support,
    (∀ r : K.rays c, r.1 ∉ K.rays d → z.1 r = 0) →
    (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z) ∈
      (B.fan d).support := by
  intro d c h hc z hz hzH
  obtain ⟨κ, hκ, hzκ⟩ := (B.fan c).mem_support.mp hz
  obtain ⟨s, hsfin, hsli, hκeq⟩ := B.isSimplicial c κ hκ
  have hzκ' : z ∈ PointedCone.hull ℝ s := by
    rw [hκeq]
    exact hzκ
  obtain ⟨ξ, hξsupp, hξpos, hξsum⟩ := mem_hull_set.mp hzκ'
  have hgen : ∀ w ∈ s, ∀ r : K.rays c, 0 ≤ w.1 r := fun w hw r =>
    gen_nonneg_aux B c κ hκ w (by rw [← hκeq]; exact subset_hull hw) r
  set T := {y ∈ s | ∀ r : K.rays c, r.1 ∉ K.rays d → y.1 r = 0} with hTdef
  have hTsub : T ⊆ s := fun y hy => hy.1
  have hFface : (PointedCone.hull ℝ T).IsFaceOf κ := by
    rw [← hκeq]
    exact isFaceOf_hull_of_subset hsli hTsub
  have hzF : z ∈ PointedCone.hull ℝ T := by
    rw [mem_hull_set]
    refine ⟨ξ, ?_, hξpos, hξsum⟩
    intro w hw
    have hwne : ξ w ≠ 0 := Finsupp.mem_support_iff.mp hw
    have hws : w ∈ s := hξsupp hw
    refine ⟨hws, ?_⟩
    intro r hr
    have hsum0 : (∑ y ∈ ξ.support, ξ y * y.1 r) = 0 := by
      rw [← coord_sum_aux c ξ r, hξsum]
      exact hzH r hr
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy => mul_nonneg (hξpos y)
        (hgen y (hξsupp (Finset.mem_coe.mp hy)) r))).mp hsum0 w
      (Finset.mem_coe.mp hw)
    rcases mul_eq_zero.mp hterm with h0 | h0
    · exact absurd h0 hwne
    · exact h0
  have hFmem : PointedCone.hull ℝ T ∈ (B.fan c).cones :=
    (B.fan c).mem_of_isFaceOf hκ hFface
  have hFsupp : ∀ v ∈ PointedCone.hull ℝ T, ∀ r : K.rays c,
      r.1 ∉ K.rays d → v.1 r = 0 := by
    intro v hv r hr
    obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp hv
    rw [← hηsum, coord_sum_aux c η r]
    apply Finset.sum_eq_zero
    intro y hy
    have hyT : y ∈ T := hηsupp (Finset.mem_coe.mpr hy)
    rw [hyT.2 r hr, mul_zero]
  have hρFmem : ((PointedCone.hull ℝ T).map
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) ∈
      (B.fan d).cones := by
    rw [B.face_compat c d h hc]
    exact ⟨PointedCone.hull ℝ T, ⟨hFmem, hFsupp⟩, rfl⟩
  exact (B.fan d).mem_support.mpr ⟨_, hρFmem, PointedCone.mem_map.mpr ⟨z, hzF, rfl⟩⟩

theorem ρEτ_aux {K : ConeComplex.{u}} : ∀ (d e : K.Cell) (h : K.rays d ⊆ K.rays e)
    (τ : PointedCone ℝ ((K.rays d → ℝ) × ℝ)),
    (τ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)).map
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) = τ := by
  intro d e h τ
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := PointedCone.mem_map.mp hx
    obtain ⟨z, hzτ, hzy⟩ := PointedCone.mem_map.mp hy
    rw [← hxy, ← hzy, ρE_aux d e h z]
    exact hzτ
  · intro hx
    exact PointedCone.mem_map.mpr ⟨((Function.ExtendByZero.linearMap ℝ ℝ
      (Set.inclusion h)).prodMap LinearMap.id) x,
      PointedCone.mem_map.mpr ⟨x, hx, rfl⟩, ρE_aux d e h x⟩

theorem Eρτ_aux {K : ConeComplex.{u}} : ∀ (d e : K.Cell) (h : K.rays d ⊆ K.rays e)
    (τ : PointedCone ℝ ((K.rays e → ℝ) × ℝ)),
    (∀ x ∈ τ, ∀ r : K.rays e, r.1 ∉ K.rays d → x.1 r = 0) →
    (τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)).map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) = τ := by
  intro d e h τ hτover
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := PointedCone.mem_map.mp hx
    obtain ⟨z, hzτ, hzy⟩ := PointedCone.mem_map.mp hy
    rw [← hxy, ← hzy, Eρ_aux d e h z (hτover z hzτ)]
    exact hzτ
  · intro hx
    exact PointedCone.mem_map.mpr
      ⟨((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) x,
        PointedCone.mem_map.mpr ⟨x, hx, rfl⟩, Eρ_aux d e h x (hτover x hx)⟩

private theorem star_boundary_vis_aux {K : ConeComplex.{u}} (B : K.Cobordism) :
    ∀ (c : K.Cell) (u : (K.rays c → ℝ) × ℝ),
    u = (0, -1) ∨ u = (0, 1) → ∀ (G : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
    G ∈ (B.fan c).cones → G ∈ fanBoundaryCones (B.fan c) u →
    ∀ x ∈ G, (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → x ∉ τ) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • u ∉ (B.fan c).support := by
  classical
  have hπnn := πnn_aux B
  have hLemmaVneg : ∀ (c : K.Cell) (G : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      G ∈ (B.fan c).cones → G ∈ fanBoundaryCones (B.fan c) (0, -1) →
      ∀ x ∈ G, (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → x ∉ τ) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • (0, -1) ∉ (B.fan c).support := by
    intro c G hG hGbd x hxG hxri
    obtain ⟨s, hsfin, hsli, hGeq⟩ := B.isSimplicial c G hG
    obtain ⟨-, y0, hy0G, hy0ri, hy0vis⟩ := mem_fanBoundaryCones.mp hGbd
    have haκ_bdd : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ w : K.rays c → ℝ, (∃ t, (w, t) ∈ κ) →
        BddBelow {t | (w, t) ∈ κ} := by
      intro κ hκ w hw
      have hw0 : 0 ≤ w :=
        hπnn c (w, hw.choose) ((B.fan c).mem_support.mpr ⟨κ, hκ, hw.choose_spec⟩)
      obtain ⟨A, Bd, -, hfib⟩ := B.fiber_segment c w hw0
      refine ⟨A, fun t ht => ?_⟩
      have htS : (w, t) ∈ (B.fan c).support := (B.fan c).subset_support hκ ht
      have htIcc : t ∈ Set.Icc A Bd := by
        have h : t ∈ {t | (w, t) ∈ (B.fan c).support} := htS
        rwa [hfib] at h
      exact htIcc.1
    have haκ_le : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ (w : K.rays c → ℝ) (t : ℝ), (w, t) ∈ κ →
        sInf {t | (w, t) ∈ κ} ≤ t :=
      fun κ hκ w t ht => csInf_le (haκ_bdd κ hκ w ⟨t, ht⟩) ht
    have hle_haκ : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ (w : K.rays c → ℝ) (b : ℝ),
        (∃ t, (w, t) ∈ κ) → (∀ t, (w, t) ∈ κ → b ≤ t) → b ≤ sInf {t | (w, t) ∈ κ} := by
      intro κ hκ w b hw hb
      obtain ⟨t0, ht0⟩ := hw
      exact le_csInf (Set.nonempty_of_mem ht0) (fun t ht => hb t ht)
    have haκ_exists_lt : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ w : K.rays c → ℝ, (∃ t, (w, t) ∈ κ) →
        ∀ ε : ℝ, 0 < ε → ∃ t, (w, t) ∈ κ ∧ t < sInf {t | (w, t) ∈ κ} + ε := by
      intro κ hκ w hw ε hε
      obtain ⟨t0, ht0⟩ := hw
      obtain ⟨t, ht, htlt⟩ :=
        exists_lt_of_csInf_lt (Set.nonempty_of_mem (s := {t | (w, t) ∈ κ}) ht0)
          (lt_add_of_pos_right _ hε)
      exact ⟨t, ht, htlt⟩
    have haκ_convex : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ (w1 w2 : K.rays c → ℝ),
        (∃ t, (w1, t) ∈ κ) → (∃ t, (w2, t) ∈ κ) →
        ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        sInf {t | (θ • w1 + (1 - θ) • w2, t) ∈ κ} ≤
          θ * sInf {t | (w1, t) ∈ κ} + (1 - θ) * sInf {t | (w2, t) ∈ κ} := by
      intro κ hκ w1 w2 hw1 hw2 θ hθ
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨t1, ht1, ht1lt⟩ := haκ_exists_lt κ hκ w1 hw1 ε hε
      obtain ⟨t2, ht2, ht2lt⟩ := haκ_exists_lt κ hκ w2 hw2 ε hε
      have hmem : (θ • w1 + (1 - θ) • w2, θ * t1 + (1 - θ) * t2) ∈ κ := by
        have h1 : (θ : ℝ) • (w1, t1) ∈ κ := κ.smul_mem hθ.1 ht1
        have h2 : ((1 - θ) : ℝ) • (w2, t2) ∈ κ :=
          κ.smul_mem (by linarith [hθ.2]) ht2
        have h3 := κ.add_mem h1 h2
        have heq : (θ : ℝ) • (w1, t1) + ((1 - θ) : ℝ) • (w2, t2) =
            (θ • w1 + (1 - θ) • w2, θ * t1 + (1 - θ) * t2) := by
          ext <;> simp [smul_eq_mul] <;> ring
        rwa [heq] at h3
      calc sInf {t | (θ • w1 + (1 - θ) • w2, t) ∈ κ}
          ≤ θ * t1 + (1 - θ) * t2 := haκ_le κ hκ _ _ hmem
        _ ≤ θ * (sInf {t | (w1, t) ∈ κ} + ε) + (1 - θ) * (sInf {t | (w2, t) ∈ κ} + ε) := by
            have h1 := mul_le_mul_of_nonneg_left ht1lt.le hθ.1
            have h2 : (1 - θ) * t2 ≤ (1 - θ) * (sInf {t | (w2, t) ∈ κ} + ε) :=
              mul_le_mul_of_nonneg_left ht2lt.le (by linarith [hθ.2])
            linarith [h1, h2]
        _ = θ * sInf {t | (w1, t) ∈ κ} + (1 - θ) * sInf {t | (w2, t) ∈ κ} + ε := by ring
    have hφconc : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → G ≤ κ →
        ∀ x ∈ G, ∀ y ∈ G, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        θ * (x.2 - sInf {t | (x.1, t) ∈ κ}) + (1 - θ) * (y.2 - sInf {t | (y.1, t) ∈ κ}) ≤
          (θ • x + (1 - θ) • y).2 -
            sInf {t | ((θ • x + (1 - θ) • y).1, t) ∈ κ} := by
      intro κ hκ hκG x hxG y hyG θ hθ
      have combo_aux1 : (θ • x + (1 - θ) • y).1 = θ • x.1 + (1 - θ) • y.1 := rfl
      have combo_aux2 : (θ • x + (1 - θ) • y).2 = θ * x.2 + (1 - θ) * y.2 := by
        simp [smul_eq_mul]
      have hxκ : x ∈ κ := hκG hxG
      have hyκ : y ∈ κ := hκG hyG
      have hconv := haκ_convex κ hκ x.1 y.1 ⟨x.2, hxκ⟩ ⟨y.2, hyκ⟩ θ hθ
      rw [combo_aux2, combo_aux1]
      linarith [hconv]
    obtain ⟨A0, Bd0, -, hfib0⟩ :=
      B.fiber_segment c y0.1 (hπnn c y0 ((B.fan c).subset_support hG hy0G))
    have hy0A : y0.2 = A0 :=
      fiber_bot_aux B c y0 ((B.fan c).subset_support hG hy0G) hy0vis A0 Bd0 hfib0
    have hφG0 : y0.2 - sInf {t | (y0.1, t) ∈ G} = 0 := by
      have hsInf_eq : sInf {t | (y0.1, t) ∈ G} = y0.2 :=
        le_antisymm (haκ_le G hG y0.1 y0.2 hy0G)
          (hle_haκ G hG y0.1 y0.2 ⟨y0.2, hy0G⟩ (fun t ht => by
            have htS : (y0.1, t) ∈ (B.fan c).support := (B.fan c).subset_support hG ht
            have htIcc : t ∈ Set.Icc A0 Bd0 := by
              have h : t ∈ {t | (y0.1, t) ∈ (B.fan c).support} := htS
              rwa [hfib0] at h
            rw [hy0A]
            exact htIcc.1))
      rw [hsInf_eq, sub_self]
    have hφGnn : ∀ z ∈ G, 0 ≤ z.2 - sInf {t | (z.1, t) ∈ G} := by
      intro z hz
      have h1 := haκ_le G hG z.1 z.2 hz
      linarith [h1]
    have hφGeq : ∀ z ∈ G,
        (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → z ∉ τ) →
        z.2 - sInf {t | (z.1, t) ∈ G} = 0 := fun z hz hzri =>
      conc_min_aux c G s hsfin hsli hGeq.symm (fun x => x.2 - sInf {t | (x.1, t) ∈ G})
        (hφconc G hG (le_refl G)) hφGnn y0 hy0G hy0ri hφG0 z hz hzri
    by_contra hnotvis
    have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0, x + ε • (0, -1) ∈ (B.fan c).support :=
      (not_eventually.mp hnotvis).mono (fun ε hε => not_not.mp hε)
    have hevκ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ κ ∈ (B.fan c).cones,
        x ∉ κ → x + ε • (0, -1) ∉ κ := by
      apply ((B.fan c).finite_cones.eventually_all).mpr
      intro κ hκ
      by_cases hxκ : x ∈ κ
      · exact Filter.Eventually.of_forall (fun ε hnot => absurd hxκ hnot)
      · have htend : Tendsto (fun ε : ℝ => x + ε • (0, -1)) (𝓝[>] 0) (𝓝 x) := by
          have hcont : Continuous fun ε : ℝ => x + ε • (0, -1) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        obtain ⟨sfin, hsfin⟩ := ((B.fan c).isToricCone hκ).fg
        have hκeq : κ = PointedCone.hull ℝ (sfin : Set ((K.rays c → ℝ) × ℝ)) := hsfin.symm
        have hκclosed : IsClosed ((κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :
            Set ((K.rays c → ℝ) × ℝ)) := by
          rw [hκeq]
          exact closed_hull_aux B c _ sfin.finite_toSet
        have hev := htend.eventually (hκclosed.isOpen_compl.mem_nhds hxκ)
        filter_upwards [hev] with ε hεmem _
        exact hεmem
    obtain ⟨ε0, hε0⟩ := ((hfreq.and_eventually hevκ).and_eventually
      self_mem_nhdsWithin).exists
    obtain ⟨κ', hκ'mem, hqκ'⟩ := (B.fan c).mem_support.mp hε0.1.1
    have hε0pos : 0 < ε0 := hε0.2
    have hxκ' : x ∈ κ' := by
      by_contra hnot
      exact hε0.1.2 κ' hκ'mem hnot hqκ'
    have hGκ' : G ≤ κ' := by
      have hinf := (B.fan c).inf_isFaceOf_left hG hκ'mem
      have heq : G ⊓ κ' = G := by
        by_contra hne
        exact hxri _ hinf hne ⟨hxG, hxκ'⟩
      exact inf_eq_left.mp heq
    have hbelow : (x.1, x.2 - ε0) ∈ κ' := by
      have hpoint : x + ε0 • (0, -1) = (x.1, x.2 - ε0) := by
        ext <;> simp [smul_eq_mul] <;> ring
      rwa [hpoint] at hqκ'
    have hφκ'nn : ∀ z ∈ G,
        (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → z ∉ τ) →
        0 ≤ z.2 - sInf {t | (z.1, t) ∈ κ'} := by
      intro z hzG hzri
      have hle : sInf {t | (z.1, t) ∈ κ'} ≤ sInf {t | (z.1, t) ∈ G} :=
        csInf_le_csInf (haκ_bdd κ' hκ'mem z.1 ⟨z.2, hGκ' hzG⟩) (Set.nonempty_of_mem hzG)
          (fun t ht => hGκ' ht)
      have hGeq0 := hφGeq z hzG hzri
      linarith [hle, hGeq0]
    have hφκ'y0 : y0.2 - sInf {t | (y0.1, t) ∈ κ'} = 0 := by
      have hsInf_eq : sInf {t | (y0.1, t) ∈ κ'} = y0.2 :=
        le_antisymm (haκ_le κ' hκ'mem y0.1 y0.2 (hGκ' hy0G))
          (hle_haκ κ' hκ'mem y0.1 y0.2 ⟨y0.2, hGκ' hy0G⟩ (fun t ht => by
            have htS : (y0.1, t) ∈ (B.fan c).support := (B.fan c).subset_support hκ'mem ht
            have htIcc : t ∈ Set.Icc A0 Bd0 := by
              have h : t ∈ {t | (y0.1, t) ∈ (B.fan c).support} := htS
              rwa [hfib0] at h
            rw [hy0A]
            exact htIcc.1))
      rw [hsInf_eq, sub_self]
    have hφκ'xge : ε0 ≤ x.2 - sInf {t | (x.1, t) ∈ κ'} := by
      have h1 := haκ_le κ' hκ'mem x.1 (x.2 - ε0) hbelow
      linarith [h1]
    obtain ⟨ηx, hηxsupp, hηxpos, hηxsum⟩ := coord_spec_aux c G s hGeq.symm x hxG
    obtain ⟨η0, hη0supp, hη0pos, hη0sum⟩ := coord_spec_aux c G s hGeq.symm y0 hy0G
    have hη0pos' : ∀ g ∈ s, 0 < η0 g :=
      (ri_iff_aux c G s hsli hGeq.symm y0 η0 hη0supp hη0pos hη0sum).mp hy0ri
    haveI : Fintype s := hsfin.fintype
    obtain ⟨σ, hσpos, hσlt⟩ := σexists_aux c s.toFinset η0 ηx
      (fun g hg => hη0pos' g (Set.mem_toFinset.mp hg)) (fun g hg => hηxpos g)
    set η' := (1 + σ) • η0 - σ • ηx with hη'def
    set x' := (1 + σ) • y0 - σ • x with hx'def
    have hη'val : ∀ g, η' g = (1 + σ) * η0 g - σ * ηx g := by
      intro g
      rw [hη'def]
      simp [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have hη0eq : ∀ g ∉ s, η0 g = 0 := fun g hg =>
      by_contra fun h0 => hg (hη0supp g h0)
    have hηxeq : ∀ g ∉ s, ηx g = 0 := fun g hg =>
      by_contra fun h0 => hg (hηxsupp g h0)
    have hη'supp : ∀ g, η' g ≠ 0 → g ∈ s := by
      intro g hg
      by_contra hgs
      rw [hη'val, hη0eq g hgs, hηxeq g hgs] at hg
      simp at hg
    have hη'pos : ∀ g, 0 ≤ η' g := by
      intro g
      by_cases hg : g ∈ s
      · rw [hη'val]
        have h1 := hσlt g (Set.mem_toFinset.mpr hg)
        have h2 := mul_nonneg hσpos.le (hη0pos g)
        nlinarith [h1, h2]
      · rw [hη'val, hη0eq g hg, hηxeq g hg]
        simp
    have hη'sum : η'.sum (fun m r => r • m) = x' := by
      have h2 : (Finsupp.linearCombination ℝ id) η' = x' := by
        rw [hη'def, hx'def, map_sub, map_smul, map_smul]
        simp only [Finsupp.linearCombination_apply, id_eq]
        rw [hη0sum, hηxsum]
      simpa [Finsupp.linearCombination_apply] using h2
    have hx'Γ : x' ∈ G := by
      rw [← hGeq]
      exact mem_hull_set.mpr ⟨η',
        fun g hg => hη'supp g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)),
        hη'pos, hη'sum⟩
    have hx'ri : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        τ.IsFaceOf G → τ ≠ G → x' ∉ τ := by
      apply (ri_iff_aux c G s hsli hGeq.symm x' η' hη'supp hη'pos hη'sum).mpr
      intro g hg
      rw [hη'val]
      have h1 := hσlt g (Set.mem_toFinset.mpr hg)
      have h2 := mul_pos hσpos (hη0pos' g hg)
      nlinarith [h1, h2]
    have hθIcc : (1 : ℝ) / (1 + σ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg zero_le_one (by linarith [hσpos.le]), ?_⟩
      rw [div_le_one (by linarith [hσpos.le] : (0 : ℝ) < 1 + σ)]
      linarith [hσpos.le]
    have hθlt1 : (1 : ℝ) / (1 + σ) < 1 := by
      rw [div_lt_one (by linarith [hσpos.le] : (0 : ℝ) < 1 + σ)]
      linarith [hσpos]
    have combo_aux_y0 : (1 / (1 + σ)) • x' + (1 - 1 / (1 + σ)) • x = y0 := by
      rw [hx'def]
      exact combo_aux c σ hσpos y0 x
    have hconc := hφconc κ' hκ'mem hGκ' x' hx'Γ x hxG (1 / (1 + σ)) hθIcc
    rw [combo_aux_y0, hφκ'y0] at hconc
    have h1 : (0 : ℝ) ≤ (1 / (1 + σ)) * (x'.2 - sInf {t | (x'.1, t) ∈ κ'}) :=
      mul_nonneg hθIcc.1 (hφκ'nn x' hx'Γ hx'ri)
    have h2 : (0 : ℝ) < (1 - 1 / (1 + σ)) * ε0 :=
      mul_pos (by linarith [hθlt1]) hε0pos
    have h3 : (1 - 1 / (1 + σ)) * ε0 ≤
        (1 - 1 / (1 + σ)) * (x.2 - sInf {t | (x.1, t) ∈ κ'}) :=
      mul_le_mul_of_nonneg_left hφκ'xge (by linarith [hθIcc.2])
    linarith [hconc, h1, h2, h3]
  have hLemmaVpos : ∀ (c : K.Cell) (G : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      G ∈ (B.fan c).cones → G ∈ fanBoundaryCones (B.fan c) (0, 1) →
      ∀ x ∈ G, (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → x ∉ τ) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • (0, 1) ∉ (B.fan c).support := by
    intro c G hG hGbd x hxG hxri
    obtain ⟨s, hsfin, hsli, hGeq⟩ := B.isSimplicial c G hG
    obtain ⟨-, y0, hy0G, hy0ri, hy0vis⟩ := mem_fanBoundaryCones.mp hGbd
    have haκ_bddAbove : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ w : K.rays c → ℝ, (∃ t, (w, t) ∈ κ) →
        BddAbove {t | (w, t) ∈ κ} := by
      intro κ hκ w hw
      have hw0 : 0 ≤ w :=
        hπnn c (w, hw.choose) ((B.fan c).mem_support.mpr ⟨κ, hκ, hw.choose_spec⟩)
      obtain ⟨A, Bd, -, hfib⟩ := B.fiber_segment c w hw0
      refine ⟨Bd, fun t ht => ?_⟩
      have htS : (w, t) ∈ (B.fan c).support := (B.fan c).subset_support hκ ht
      have htIcc : t ∈ Set.Icc A Bd := by
        have h : t ∈ {t | (w, t) ∈ (B.fan c).support} := htS
        rwa [hfib] at h
      exact htIcc.2
    have hle_csSup : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ (w : K.rays c → ℝ) (t : ℝ), (w, t) ∈ κ →
        t ≤ sSup {t | (w, t) ∈ κ} :=
      fun κ hκ w t ht => le_csSup (haκ_bddAbove κ hκ w ⟨t, ht⟩) ht
    have hcsSup_le : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ (w : K.rays c → ℝ) (b : ℝ),
        (∃ t, (w, t) ∈ κ) → (∀ t, (w, t) ∈ κ → t ≤ b) → sSup {t | (w, t) ∈ κ} ≤ b := by
      intro κ hκ w b hw hb
      obtain ⟨t0, ht0⟩ := hw
      exact csSup_le (Set.nonempty_of_mem ht0) (fun t ht => hb t ht)
    have haκ_exists_gt : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ w : K.rays c → ℝ, (∃ t, (w, t) ∈ κ) →
        ∀ ε : ℝ, 0 < ε → ∃ t, (w, t) ∈ κ ∧ sSup {t | (w, t) ∈ κ} - ε < t := by
      intro κ hκ w hw ε hε
      by_contra hcon
      push_neg at hcon
      obtain ⟨t0, ht0⟩ := hw
      have hle := csSup_le (Set.nonempty_of_mem (s := {t | (w, t) ∈ κ}) ht0)
        (fun t ht => hcon t ht)
      linarith [hle, hε]
    have haκ_concave : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → ∀ (w1 w2 : K.rays c → ℝ),
        (∃ t, (w1, t) ∈ κ) → (∃ t, (w2, t) ∈ κ) →
        ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        θ * sSup {t | (w1, t) ∈ κ} + (1 - θ) * sSup {t | (w2, t) ∈ κ} ≤
          sSup {t | (θ • w1 + (1 - θ) • w2, t) ∈ κ} := by
      intro κ hκ w1 w2 hw1 hw2 θ hθ
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨t1, ht1, ht1gt⟩ := haκ_exists_gt κ hκ w1 hw1 ε hε
      obtain ⟨t2, ht2, ht2gt⟩ := haκ_exists_gt κ hκ w2 hw2 ε hε
      have hmem : (θ • w1 + (1 - θ) • w2, θ * t1 + (1 - θ) * t2) ∈ κ := by
        have h1 : (θ : ℝ) • (w1, t1) ∈ κ := κ.smul_mem hθ.1 ht1
        have h2 : ((1 - θ) : ℝ) • (w2, t2) ∈ κ :=
          κ.smul_mem (by linarith [hθ.2]) ht2
        have h3 := κ.add_mem h1 h2
        have heq : (θ : ℝ) • (w1, t1) + ((1 - θ) : ℝ) • (w2, t2) =
            (θ • w1 + (1 - θ) • w2, θ * t1 + (1 - θ) * t2) := by
          ext <;> simp [smul_eq_mul] <;> ring
        rwa [heq] at h3
      have combo_aux_le : θ * t1 + (1 - θ) * t2 ≤
          sSup {t | (θ • w1 + (1 - θ) • w2, t) ∈ κ} :=
        le_csSup (haκ_bddAbove κ hκ _ ⟨θ * t1 + (1 - θ) * t2, hmem⟩) hmem
      have e1 : sSup {t | (w1, t) ∈ κ} ≤ t1 + ε := by linarith [ht1gt]
      have e2 : sSup {t | (w2, t) ∈ κ} ≤ t2 + ε := by linarith [ht2gt]
      calc θ * sSup {t | (w1, t) ∈ κ} + (1 - θ) * sSup {t | (w2, t) ∈ κ}
          ≤ θ * (t1 + ε) + (1 - θ) * (t2 + ε) :=
            add_le_add (mul_le_mul_of_nonneg_left e1 hθ.1)
              (mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ 1 - θ by linarith [hθ.2]))
        _ = θ * t1 + (1 - θ) * t2 + ε := by ring
        _ ≤ sSup {t | (θ • w1 + (1 - θ) • w2, t) ∈ κ} + ε := by linarith [combo_aux_le]
    have hφconc_pos : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        κ ∈ (B.fan c).cones → G ≤ κ →
        ∀ x ∈ G, ∀ y ∈ G, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        θ * (sSup {t | (x.1, t) ∈ κ} - x.2) + (1 - θ) * (sSup {t | (y.1, t) ∈ κ} - y.2) ≤
          sSup {t | ((θ • x + (1 - θ) • y).1, t) ∈ κ} - (θ • x + (1 - θ) • y).2 := by
      intro κ hκ hκG x hxG y hyG θ hθ
      have combo_aux1 : (θ • x + (1 - θ) • y).1 = θ • x.1 + (1 - θ) • y.1 := rfl
      have combo_aux2 : (θ • x + (1 - θ) • y).2 = θ * x.2 + (1 - θ) * y.2 := by
        simp [smul_eq_mul]
      have hxκ : x ∈ κ := hκG hxG
      have hyκ : y ∈ κ := hκG hyG
      have hconv := haκ_concave κ hκ x.1 y.1 ⟨x.2, hxκ⟩ ⟨y.2, hyκ⟩ θ hθ
      rw [combo_aux2, combo_aux1]
      linarith [hconv]
    obtain ⟨A0, Bd0, -, hfib0⟩ :=
      B.fiber_segment c y0.1 (hπnn c y0 ((B.fan c).subset_support hG hy0G))
    have hy0Bd : y0.2 = Bd0 :=
      fiber_top_aux B c y0 ((B.fan c).subset_support hG hy0G) hy0vis A0 Bd0 hfib0
    have hφG0p : sSup {t | (y0.1, t) ∈ G} - y0.2 = 0 := by
      have hsSup_eq : sSup {t | (y0.1, t) ∈ G} = y0.2 :=
        le_antisymm (hcsSup_le G hG y0.1 y0.2 ⟨y0.2, hy0G⟩ (fun t ht => by
          have htS : (y0.1, t) ∈ (B.fan c).support := (B.fan c).subset_support hG ht
          have htIcc : t ∈ Set.Icc A0 Bd0 := by
            have h : t ∈ {t | (y0.1, t) ∈ (B.fan c).support} := htS
            rwa [hfib0] at h
          rw [hy0Bd]
          exact htIcc.2))
          (hle_csSup G hG y0.1 y0.2 hy0G)
      rw [hsSup_eq, sub_self]
    have hφGnnP : ∀ z ∈ G, 0 ≤ sSup {t | (z.1, t) ∈ G} - z.2 := by
      intro z hz
      have h1 := hle_csSup G hG z.1 z.2 hz
      linarith [h1]
    have hφGeqP : ∀ z ∈ G,
        (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → z ∉ τ) →
        sSup {t | (z.1, t) ∈ G} - z.2 = 0 := fun z hz hzri =>
      conc_min_aux c G s hsfin hsli hGeq.symm (fun x => sSup {t | (x.1, t) ∈ G} - x.2)
        (hφconc_pos G hG (le_refl G)) hφGnnP y0 hy0G hy0ri hφG0p z hz hzri
    by_contra hnotvis
    have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0, x + ε • (0, 1) ∈ (B.fan c).support :=
      (not_eventually.mp hnotvis).mono (fun ε hε => not_not.mp hε)
    have hevκ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ κ ∈ (B.fan c).cones,
        x ∉ κ → x + ε • (0, 1) ∉ κ := by
      apply ((B.fan c).finite_cones.eventually_all).mpr
      intro κ hκ
      by_cases hxκ : x ∈ κ
      · exact Filter.Eventually.of_forall (fun ε hnot => absurd hxκ hnot)
      · have htend : Tendsto (fun ε : ℝ => x + ε • (0, 1)) (𝓝[>] 0) (𝓝 x) := by
          have hcont : Continuous fun ε : ℝ => x + ε • (0, 1) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        obtain ⟨sfin, hsfin⟩ := ((B.fan c).isToricCone hκ).fg
        have hκeq : κ = PointedCone.hull ℝ (sfin : Set ((K.rays c → ℝ) × ℝ)) := hsfin.symm
        have hκclosed : IsClosed ((κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :
            Set ((K.rays c → ℝ) × ℝ)) := by
          rw [hκeq]
          exact closed_hull_aux B c _ sfin.finite_toSet
        have hev := htend.eventually (hκclosed.isOpen_compl.mem_nhds hxκ)
        filter_upwards [hev] with ε hεmem _
        exact hεmem
    obtain ⟨ε0, hε0⟩ := ((hfreq.and_eventually hevκ).and_eventually
      self_mem_nhdsWithin).exists
    obtain ⟨κ', hκ'mem, hqκ'⟩ := (B.fan c).mem_support.mp hε0.1.1
    have hε0pos : 0 < ε0 := hε0.2
    have hxκ' : x ∈ κ' := by
      by_contra hnot
      exact hε0.1.2 κ' hκ'mem hnot hqκ'
    have hGκ' : G ≤ κ' := by
      have hinf := (B.fan c).inf_isFaceOf_left hG hκ'mem
      have heq : G ⊓ κ' = G := by
        by_contra hne
        exact hxri _ hinf hne ⟨hxG, hxκ'⟩
      exact inf_eq_left.mp heq
    have habove : (x.1, x.2 + ε0) ∈ κ' := by
      have hpoint : x + ε0 • (0, 1) = (x.1, x.2 + ε0) := by
        ext <;> simp [smul_eq_mul]
      rwa [hpoint] at hqκ'
    have hφκ'nnP : ∀ z ∈ G,
        (∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf G → τ ≠ G → z ∉ τ) →
        0 ≤ sSup {t | (z.1, t) ∈ κ'} - z.2 := by
      intro z hzG hzri
      have hle : sSup {t | (z.1, t) ∈ G} ≤ sSup {t | (z.1, t) ∈ κ'} :=
        csSup_le_csSup (haκ_bddAbove κ' hκ'mem z.1 ⟨z.2, hGκ' hzG⟩) (Set.nonempty_of_mem hzG)
          (fun t ht => hGκ' ht)
      have hGeq0 := hφGeqP z hzG hzri
      linarith [hle, hGeq0]
    have hφκ'y0P : sSup {t | (y0.1, t) ∈ κ'} - y0.2 = 0 := by
      have hsSup_eq : sSup {t | (y0.1, t) ∈ κ'} = y0.2 :=
        le_antisymm (hcsSup_le κ' hκ'mem y0.1 y0.2 ⟨y0.2, hGκ' hy0G⟩ (fun t ht => by
          have htS : (y0.1, t) ∈ (B.fan c).support := (B.fan c).subset_support hκ'mem ht
          have htIcc : t ∈ Set.Icc A0 Bd0 := by
            have h : t ∈ {t | (y0.1, t) ∈ (B.fan c).support} := htS
            rwa [hfib0] at h
          rw [hy0Bd]
          exact htIcc.2))
          (hle_csSup κ' hκ'mem y0.1 y0.2 (hGκ' hy0G))
      rw [hsSup_eq, sub_self]
    have hφκ'xgeP : ε0 ≤ sSup {t | (x.1, t) ∈ κ'} - x.2 := by
      have h1 := hle_csSup κ' hκ'mem x.1 (x.2 + ε0) habove
      linarith [h1]
    obtain ⟨ηx, hηxsupp, hηxpos, hηxsum⟩ := coord_spec_aux c G s hGeq.symm x hxG
    obtain ⟨η0, hη0supp, hη0pos, hη0sum⟩ := coord_spec_aux c G s hGeq.symm y0 hy0G
    have hη0pos' : ∀ g ∈ s, 0 < η0 g :=
      (ri_iff_aux c G s hsli hGeq.symm y0 η0 hη0supp hη0pos hη0sum).mp hy0ri
    haveI : Fintype s := hsfin.fintype
    obtain ⟨σ, hσpos, hσlt⟩ := σexists_aux c s.toFinset η0 ηx
      (fun g hg => hη0pos' g (Set.mem_toFinset.mp hg)) (fun g hg => hηxpos g)
    set η' := (1 + σ) • η0 - σ • ηx with hη'def
    set x' := (1 + σ) • y0 - σ • x with hx'def
    have hη'val : ∀ g, η' g = (1 + σ) * η0 g - σ * ηx g := by
      intro g
      rw [hη'def]
      simp [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have hη0eq : ∀ g ∉ s, η0 g = 0 := fun g hg =>
      by_contra fun h0 => hg (hη0supp g h0)
    have hηxeq : ∀ g ∉ s, ηx g = 0 := fun g hg =>
      by_contra fun h0 => hg (hηxsupp g h0)
    have hη'supp : ∀ g, η' g ≠ 0 → g ∈ s := by
      intro g hg
      by_contra hgs
      rw [hη'val, hη0eq g hgs, hηxeq g hgs] at hg
      simp at hg
    have hη'pos : ∀ g, 0 ≤ η' g := by
      intro g
      by_cases hg : g ∈ s
      · rw [hη'val]
        have h1 := hσlt g (Set.mem_toFinset.mpr hg)
        have h2 := mul_nonneg hσpos.le (hη0pos g)
        nlinarith [h1, h2]
      · rw [hη'val, hη0eq g hg, hηxeq g hg]
        simp
    have hη'sum : η'.sum (fun m r => r • m) = x' := by
      have h2 : (Finsupp.linearCombination ℝ id) η' = x' := by
        rw [hη'def, hx'def, map_sub, map_smul, map_smul]
        simp only [Finsupp.linearCombination_apply, id_eq]
        rw [hη0sum, hηxsum]
      simpa [Finsupp.linearCombination_apply] using h2
    have hx'Γ : x' ∈ G := by
      rw [← hGeq]
      exact mem_hull_set.mpr ⟨η',
        fun g hg => hη'supp g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)),
        hη'pos, hη'sum⟩
    have hx'ri : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        τ.IsFaceOf G → τ ≠ G → x' ∉ τ := by
      apply (ri_iff_aux c G s hsli hGeq.symm x' η' hη'supp hη'pos hη'sum).mpr
      intro g hg
      rw [hη'val]
      have h1 := hσlt g (Set.mem_toFinset.mpr hg)
      have h2 := mul_pos hσpos (hη0pos' g hg)
      nlinarith [h1, h2]
    have hθIcc : (1 : ℝ) / (1 + σ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg zero_le_one (by linarith [hσpos.le]), ?_⟩
      rw [div_le_one (by linarith [hσpos.le] : (0 : ℝ) < 1 + σ)]
      linarith [hσpos.le]
    have hθlt1 : (1 : ℝ) / (1 + σ) < 1 := by
      rw [div_lt_one (by linarith [hσpos.le] : (0 : ℝ) < 1 + σ)]
      linarith [hσpos]
    have combo_aux_y0 : (1 / (1 + σ)) • x' + (1 - 1 / (1 + σ)) • x = y0 := by
      rw [hx'def]
      exact combo_aux c σ hσpos y0 x
    have hconc := hφconc_pos κ' hκ'mem hGκ' x' hx'Γ x hxG (1 / (1 + σ)) hθIcc
    rw [combo_aux_y0, hφκ'y0P] at hconc
    have h1 : (0 : ℝ) ≤ (1 / (1 + σ)) * (sSup {t | (x'.1, t) ∈ κ'} - x'.2) :=
      mul_nonneg hθIcc.1 (hφκ'nnP x' hx'Γ hx'ri)
    have h2 : (0 : ℝ) < (1 - 1 / (1 + σ)) * ε0 :=
      mul_pos (by linarith [hθlt1]) hε0pos
    have h3 : (1 - 1 / (1 + σ)) * ε0 ≤
        (1 - 1 / (1 + σ)) * (sSup {t | (x.1, t) ∈ κ'} - x.2) :=
      mul_le_mul_of_nonneg_left hφκ'xgeP (by linarith [hθIcc.2])
    linarith [hconc, h1, h2, h3]
  intro c u hu G hG hGbd x hxG hxri
  rcases hu with rfl | rfl
  · exact hLemmaVneg c G hG hGbd x hxG hxri
  · exact hLemmaVpos c G hG hGbd x hxG hxri


/-- Boundary structure of a rational star subdivision of a cobordism: the lower and
upper boundary cones of the subdivided fans are closed under passing to faces, and there
are subdivisions of `K` whose cones are the projections of those boundary cones. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure"]
theorem ConeComplex.Cobordism.star_boundary_structure {K : ConeComplex.{u}} {B : K.Cobordism}
    {B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    {v : (K.rays c₀ → ℝ) × ℝ}
    (hsub : B.IsRationalStarSubdivisionAt B' c₀ δ v)
    (hδ : δ ∈ (B.fan c₀).cones)
    (hv_mem : v ∈ δ)
    (hv_rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hv_ne : v ≠ 0) :
    (∀ c, ∀ σ ∈ fanBoundaryCones (B' c) (0, -1), ∀ τ, τ.IsFaceOf σ →
      τ ∈ fanBoundaryCones (B' c) (0, -1)) ∧
    (∀ c, ∀ σ ∈ fanBoundaryCones (B' c) (0, 1), ∀ τ, τ.IsFaceOf σ →
      τ ∈ fanBoundaryCones (B' c) (0, 1)) ∧
    (∃ L : K.Subdivision, ∀ c, (L.fan c).cones =
      (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
        fanBoundaryCones (B' c) (0, -1)) ∧
    (∃ U : K.Subdivision, ∀ c, (U.fan c).cones =
      (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
        fanBoundaryCones (B' c) (0, 1)) := by
  classical
  obtain ⟨hmin, hcof, hunch⟩ :=
    ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.mp hsub
  have hrays_subset : ∀ a b : K.Cell, K.faceLE a b → K.rays a ⊆ K.rays b :=
    fun a b hab =>
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hab
  have htrans : ∀ a b c : K.Cell, K.faceLE a b → K.faceLE b c → K.faceLE a c :=
    fun a b c hab hbc =>
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.1 _ _ _ hab hbc
  have hfaceLE_of_rays : ∀ (a d c : K.Cell), K.faceLE a c → K.faceLE d c →
      K.rays a ⊆ K.rays d → K.faceLE a d := by
    intro a d c hac hdc hsuba
    have huniq_c := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.2.1
      c (K.rays a) (hrays_subset a c hac)
    have huniq_d := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.2.1
      d (K.rays a) hsuba
    obtain ⟨e, ⟨hed, herays⟩, -⟩ := huniq_d
    have hec : K.faceLE e c := htrans e d c hed hdc
    have heq : e = a := huniq_c.unique ⟨hec, herays⟩ ⟨hac, rfl⟩
    rw [← heq]
    exact hed
  have hE_inj : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c),
      Function.Injective
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    intro d c h x y hxy
    have h2 : x.2 = y.2 := by
      have h3 := congrArg Prod.snd hxy
      simpa using h3
    refine Prod.ext ?_ h2
    funext r
    have h1 := congrFun (congrArg Prod.fst hxy) (Set.inclusion h r)
    simp only [LinearMap.prodMap_apply, Function.ExtendByZero.linearMap_apply] at h1
    rwa [(Set.inclusion_injective h).extend_apply x.1 0 r,
      (Set.inclusion_injective h).extend_apply y.1 0 r] at h1
  have hρE := @ρE_aux K
  have hEρ := @Eρ_aux K
  have hcoord_sum := @coord_sum_aux K
  have hgen_nonneg := gen_nonneg_aux B
  have hπnn : ∀ (c : K.Cell) (x : (K.rays c → ℝ) × ℝ),
      x ∈ (B.fan c).support → 0 ≤ x.1 := by
    intro c x hx
    have hmem : x.1 ∈ (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) := by
      rw [← B.image_support c]
      exact ⟨x, hx, rfl⟩
    exact (PointedCone.mem_positive ℝ _).mp hmem
  have hsuppE := suppE_aux B
  have hsuppH := suppH_aux B
  have hvc_ne : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c),
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) v ≠ 0 := by
    intro c h hv0
    apply hv_ne
    have h1 : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)) v.1 = 0 := by
      simpa using congrArg Prod.fst hv0
    have h2 : v.2 = 0 := by simpa using congrArg Prod.snd hv0
    refine Prod.ext ?_ h2
    funext r
    have hr := congrFun h1 (Set.inclusion h r)
    simp only [Function.ExtendByZero.linearMap_apply] at hr
    rw [(Set.inclusion_injective h).extend_apply v.1 0 r] at hr
    simpa using hr
  have hfanB' : ∀ c, (B' c).support = (B.fan c).support ∧
      ∀ σ ∈ (B' c).cones, σ.IsSimplicial := by
    intro c
    by_cases hc : K.faceLE c₀ c
    · exact starFan_support_simplicial (hcof c (hrays_subset c₀ c hc) hc) (hvc_ne c _)
        (B.isSimplicial c)
    · rw [hunch c hc]
      exact ⟨rfl, B.isSimplicial c⟩
  have hδc_spec : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)) ∈ (B.fan c).cones ∧
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) v ∈
        δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) ∧
      ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        τ.IsFaceOf (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)) →
        τ ≠ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) →
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) v ∉ τ := by
    intro c h hc
    obtain ⟨h1, h2, h3, -, -, -⟩ := isFanRationalStarSubdivision_iff.mp (hcof c h hc)
    exact ⟨h1, h2, h3⟩
  have hmin_coneB' : ∀ (c : K.Cell) (x : (K.rays c → ℝ) × ℝ),
      x ∈ (B' c).support → ∃ σ ∈ (B' c).cones, x ∈ σ ∧
        ∀ τ ∈ (B' c).cones, x ∈ τ → σ ≤ τ := by
    intro c x hx
    set S : Set (PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :=
      {τ | τ ∈ (B' c).cones ∧ x ∈ τ} with hSdef
    have hSfin : S.Finite := (B' c).finite_cones.subset (fun τ hτ => hτ.1)
    have hSne : S.Nonempty := by
      obtain ⟨τ0, hτ0, hxτ0⟩ := (B' c).mem_support.mp hx
      exact ⟨τ0, hτ0, hxτ0⟩
    obtain ⟨σ, hσmin⟩ := hSfin.exists_minimal hSne
    obtain ⟨hσmem, hxσ⟩ := hσmin.1
    refine ⟨σ, hσmem, hxσ, fun τ hτmem hxτ => ?_⟩
    have hστmem : σ ⊓ τ ∈ S :=
      ⟨(B' c).mem_of_isFaceOf hσmem ((B' c).inf_isFaceOf_left hσmem hτmem), hxσ, hxτ⟩
    exact (hσmin.2 hστmem inf_le_left).trans inf_le_right
  have hτchoice : ∀ (c : K.Cell) (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ' ∈ (B' c).cones → ∃ τ ∈ (B.fan c).cones, σ' ≤ τ := by
    intro c σ' hσ'
    by_cases hc : K.faceLE c₀ c
    · have hrays := hrays_subset c₀ c hc
      obtain ⟨-, -, -, -, -, hcones'⟩ :=
        isFanRationalStarSubdivision_iff.mp (hcof c hrays hc)
      rw [hcones' (hvc_ne c hrays)] at hσ'
      rcases hσ' with ⟨hσ'B, -⟩ | ⟨τ, hτB, hδτ, γ, hγface, -, rfl⟩
      · exact ⟨σ', hσ'B, le_refl _⟩
      · refine ⟨τ, hτB, sup_le hγface.le ?_⟩
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (hδτ (hδc_spec c hrays hc).2.1)
    · refine ⟨σ', ?_, le_refl _⟩
      rw [← hunch c hc]
      exact hσ'
  have hsupp_le : ∀ (c : K.Cell) (u : (K.rays c → ℝ) × ℝ)
      (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hσ'mem : σ' ∈ (B' c).cones)
      (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hτmem : τ ∈ (B.fan c).cones)
      (hστ : σ' ≤ τ) (p : (K.rays c → ℝ) × ℝ) (hpσ' : p ∈ σ')
      (hprel : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), ρ.IsFaceOf σ' → ρ ≠ σ' → p ∉ ρ)
      (hvis : ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • u ∉ (B.fan c).support),
      ∃ F ∈ fanBoundaryCones (B.fan c) u, σ' ≤ F := by
    intro c u σ' hσ'mem τ hτmem hστ p hpσ' hprel hvorvis
    obtain ⟨sτ, hsτfin, hsτli, hτeq⟩ := B.isSimplicial c τ hτmem
    have hpτ : p ∈ τ := hστ hpσ'
    have hpτ' : p ∈ PointedCone.hull ℝ sτ := hτeq.symm ▸ hpτ
    obtain ⟨ηp, hηpsupp0, hηppos, hηpsum⟩ := mem_hull_set.mp hpτ'
    have hηpsupp : ∀ g, ηp g ≠ 0 → g ∈ sτ := fun g hg =>
      hηpsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
    set F := PointedCone.hull ℝ {g ∈ sτ | 0 < ηp g} with hFdef
    have hFface : F.IsFaceOf τ := by
      rw [hFdef, ← hτeq]
      exact isFaceOf_hull_of_subset hsτli (Set.sep_subset sτ _)
    have hFmem : F ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hτmem hFface
    have hpF : p ∈ F := by
      rw [hFdef, mem_hull_set]
      refine ⟨ηp, ?_, hηppos, hηpsum⟩
      intro w hw
      have hwne : ηp w ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
      exact ⟨hηpsupp w hwne, lt_of_le_of_ne (hηppos w) (Ne.symm hwne)⟩
    have hprelF : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        ρ.IsFaceOf F → ρ ≠ F → p ∉ ρ :=
      (ri_iff_aux c F {g ∈ sτ | 0 < ηp g} (hsτli.mono (Set.sep_subset sτ _)) hFdef p ηp
        (fun g hg => ⟨hηpsupp g hg, lt_of_le_of_ne (hηppos g) (Ne.symm hg)⟩)
        hηppos hηpsum).mpr (fun g hg => hg.2)
    have hFbd : F ∈ fanBoundaryCones (B.fan c) u :=
      mem_fanBoundaryCones.mpr ⟨hFmem, p, hpF, hprelF, hvorvis⟩
    have hret : ∀ σ'' : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        σ'' ∈ (B.fan c).cones → σ'' ≤ τ → p ∈ σ'' →
        (∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), ρ.IsFaceOf σ'' → ρ ≠ σ'' → p ∉ ρ) →
        σ'' ≤ F := by
      intro σ'' hσ''mem hσ''τ hpσ'' hprel''
      have hσ''faceτ : σ''.IsFaceOf τ := (B.fan c).isFaceOf_of_le hτmem hσ''mem hσ''τ
      have hσ''eq : σ'' = PointedCone.hull ℝ (sτ ∩ ↑σ'') :=
        hσ''faceτ.eq_hull_inter_of_eq_hull hτeq.symm
      have hpσ''h : p ∈ PointedCone.hull ℝ (sτ ∩ ↑σ'') := (by rw [hσ''eq] at hpσ''; exact hpσ'')
      obtain ⟨ησ'', hησ''supp0, hησ''pos, hησ''sum⟩ := mem_hull_set.mp hpσ''h
      have hησ''supp : ∀ g, ησ'' g ≠ 0 → g ∈ sτ ∩ ↑σ'' := fun g hg =>
        hησ''supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
      have hηpeq : ηp = ησ'' := coord_unique_aux c sτ hsτli ηp ησ'' hηpsupp
        (fun g hg => (hησ''supp g hg).1) (by rw [hηpsum, hησ''sum])
      have hpos'' : ∀ g ∈ sτ ∩ ↑σ'', 0 < ησ'' g :=
        (ri_iff_aux c σ'' (sτ ∩ ↑σ'') (hsτli.mono Set.inter_subset_left) hσ''eq p ησ''
          hησ''supp hησ''pos hησ''sum).mp hprel''
      rw [hσ''eq, hFdef]
      exact Submodule.span_mono (fun g hg => ⟨hg.1, by rw [hηpeq]; exact hpos'' g hg⟩)
    refine ⟨F, hFbd, ?_⟩
    by_cases hc : K.faceLE c₀ c
    · have hrays := hrays_subset c₀ c hc
      set δc := δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
        LinearMap.id) with hδcdef
      set vc := ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
        LinearMap.id) v with hvcdef
      have hδspec := hδc_spec c hrays hc
      have hδcmem : δc ∈ (B.fan c).cones := hδspec.1
      have hvcmem : vc ∈ δc := hδspec.2.1
      have hvcrel : ∀ τ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          τ'.IsFaceOf δc → τ' ≠ δc → vc ∉ τ' := hδspec.2.2
      have hvcne : vc ≠ 0 := hvc_ne c hrays
      obtain ⟨-, -, -, -, -, hcones'⟩ :=
        isFanRationalStarSubdivision_iff.mp (hcof c hrays hc)
      have hσ'cases := hσ'mem
      rw [hcones' (hvc_ne c hrays)] at hσ'cases
      rcases hσ'cases with ⟨hσ'B, -⟩ | ⟨τ0, hτ0B, hδτ0, γ, hγfaceτ0, hδγ, rfl⟩
      · exact hret σ' hσ'B hστ hpσ' hprel
      · show (γ ⊔ PointedCone.hull ℝ {vc}) ≤ F
        have hγBmem : γ ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hτ0B hγfaceτ0
        have hδτ0' : δc ≤ τ0 := hδτ0
        have hδγ' : ¬ δc ≤ γ := hδγ
        obtain ⟨y, hyγ, z, hzhv, hpzz⟩ := Submodule.mem_sup.mp hpσ'
        obtain ⟨t, htnn, htz⟩ := mem_hull_singleton.mp hzhv
        have htpos : 0 < t := by
          by_contra ht0
          have ht00 : t = 0 := le_antisymm (le_of_not_gt ht0) htnn
          have hγB'mem : γ ∈ (B' c).cones := by
            rw [hcones' (hvc_ne c hrays)]
            exact Set.mem_union_left _ ⟨hγBmem, hδγ'⟩
          have hγfaceσ' : γ.IsFaceOf (γ ⊔ PointedCone.hull ℝ {vc}) :=
            (B' c).isFaceOf_of_le hσ'mem hγB'mem le_sup_left
          have hγne : γ ≠ γ ⊔ PointedCone.hull ℝ {vc} := by
            intro heqγ
            have hvcγ : vc ∈ γ := by
              have h1 : vc ∈ PointedCone.hull ℝ {vc} :=
                subset_hull (Set.mem_singleton vc)
              have h2 : vc ∈ γ ⊔ PointedCone.hull ℝ {vc} := Submodule.mem_sup_right h1
              rwa [← heqγ] at h2
            have hδγface : (δc ⊓ γ).IsFaceOf δc :=
              (B.fan c).inf_isFaceOf_left hδcmem hγBmem
            have heqδ : δc ⊓ γ = δc := by
              by_contra hne
              exact hvcrel _ hδγface hne ⟨hvcmem, hvcγ⟩
            exact hδγ' (inf_eq_left.mp heqδ)
          have hpγ : p ∈ γ := by
            have hpeq : p = y := by
              rw [← hpzz, ← htz, ht00]
              simp
            rw [hpeq]
            exact hyγ
          exact hprel γ hγfaceσ' hγne hpγ
        obtain ⟨s0, hs0fin, hs0li, hτ0eq⟩ := B.isSimplicial c τ0 hτ0B
        have hyτ0 : y ∈ τ0 := hγfaceτ0.le hyγ
        have hvcτ0 : vc ∈ τ0 := hδτ0' hvcmem
        have hyτ0' : y ∈ PointedCone.hull ℝ s0 := hτ0eq.symm ▸ hyτ0
        have hvcτ0' : vc ∈ PointedCone.hull ℝ s0 := hτ0eq.symm ▸ hvcτ0
        obtain ⟨ηy, hηysupp0, hηypos, hηysum⟩ := mem_hull_set.mp hyτ0'
        obtain ⟨ηv, hηvsupp0, hηvpos, hηvsum⟩ := mem_hull_set.mp hvcτ0'
        have hγeq : γ = PointedCone.hull ℝ (s0 ∩ ↑γ) :=
          hγfaceτ0.eq_hull_inter_of_eq_hull hτ0eq.symm
        have hδfaceτ0 : δc.IsFaceOf τ0 :=
          (B.fan c).isFaceOf_of_le hτ0B hδcmem hδτ0'
        have hδeq : δc = PointedCone.hull ℝ (s0 ∩ ↑δc) :=
          hδfaceτ0.eq_hull_inter_of_eq_hull hτ0eq.symm
        have hηy_supp_γ : ∀ g, ηy g ≠ 0 → g ∈ s0 ∩ ↑γ :=
          coord_supp_aux c s0 (s0 ∩ ↑γ) hs0li Set.inter_subset_left y ηy
            (fun g hg => hηysupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg)))
            hηypos hηysum (by rw [hγeq] at hyγ; exact hyγ)
        have hηv_supp_δ : ∀ g, ηv g ≠ 0 → g ∈ s0 ∩ ↑δc :=
          coord_supp_aux c s0 (s0 ∩ ↑δc) hs0li Set.inter_subset_left vc ηv
            (fun g hg => hηvsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg)))
            hηvpos hηvsum (by rw [hδeq] at hvcmem; exact hvcmem)
        have hηv_pos : ∀ g ∈ s0 ∩ ↑δc, 0 < ηv g :=
          (ri_iff_aux c δc (s0 ∩ ↑δc) (hs0li.mono Set.inter_subset_left) hδeq vc ηv
            hηv_supp_δ hηvpos hηvsum).mp hvcrel
        have hy_ri_γ : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
            ρ.IsFaceOf γ → ρ ≠ γ → y ∉ ρ := by
          intro ρ hρface hρne hyρ
          obtain ⟨g, hgγ, hgρ⟩ : ∃ g ∈ s0 ∩ ↑γ, g ∉ ρ := by
            by_contra hcon
            push_neg at hcon
            apply hρne
            apply le_antisymm hρface.le
            rw [hγeq]
            exact Submodule.span_le.mpr (fun w hw => hcon w hw)
          have hρB : ρ ∈ (B.fan c).cones :=
            (B.fan c).mem_of_isFaceOf hγBmem hρface
          have hδρ : ¬ δc ≤ ρ := fun hle => hδγ' (hle.trans hρface.le)
          have hσ''mem : (ρ ⊔ PointedCone.hull ℝ {vc}) ∈ (B' c).cones := by
            rw [hcones' (hvc_ne c hrays)]
            exact Set.mem_union_right _ ⟨τ0, hτ0B, hδτ0', ρ, hρface.trans hγfaceτ0, hδρ, rfl⟩
          have hσ''le : ρ ⊔ PointedCone.hull ℝ {vc} ≤ γ ⊔ PointedCone.hull ℝ {vc} :=
            sup_le (le_trans hρface.le le_sup_left) le_sup_right
          have hσ''face : (ρ ⊔ PointedCone.hull ℝ {vc}).IsFaceOf (γ ⊔ PointedCone.hull ℝ {vc}) :=
            (B' c).isFaceOf_of_le hσ'mem hσ''mem hσ''le
          have hpσ'' : p ∈ ρ ⊔ PointedCone.hull ℝ {vc} := by
            rw [← hpzz, ← htz]
            exact add_mem (Submodule.mem_sup_left hyρ)
              (Submodule.mem_sup_right ((PointedCone.hull ℝ {vc}).smul_mem htnn (subset_hull (Set.mem_singleton vc))))
          have hgσ' : g ∈ γ ⊔ PointedCone.hull ℝ {vc} := Submodule.mem_sup_left hgγ.2
          have hgσ'' : g ∉ ρ ⊔ PointedCone.hull ℝ {vc} := by
            intro hgmem
            obtain ⟨y', hy'ρ, z', hz'v, hgzz⟩ := Submodule.mem_sup.mp hgmem
            obtain ⟨t', ht'nn, ht'z⟩ := mem_hull_singleton.mp hz'v
            have hgτ0 : g ∈ τ0 := hγfaceτ0.le hgγ.2
            have hgτ0' : g ∈ PointedCone.hull ℝ s0 := hτ0eq.symm ▸ hgτ0
            obtain ⟨ηg, hηgsupp0, hηgpos, hηgsum⟩ := mem_hull_set.mp hgτ0'
            have hηgsingle : ηg = Finsupp.single g 1 := by
              symm
              apply coord_unique_aux c s0 hs0li
              · intro w hw
                rw [Finsupp.single_apply] at hw
                by_cases hgw : g = w
                · exact hgw.symm ▸ hgγ.1
                · rw [if_neg hgw] at hw
                  exact (hw rfl).elim
              · intro w hw
                exact hηgsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw))
              · rw [Finsupp.sum_single_index (by simp), one_smul, hηgsum]
            have hy'τ0 : y' ∈ τ0 := hγfaceτ0.le (hρface.le hy'ρ)
            have hy'τ0' : y' ∈ PointedCone.hull ℝ s0 := hτ0eq.symm ▸ hy'τ0
            obtain ⟨ηy', hηy'supp0, hηy'pos, hηy'sum⟩ := mem_hull_set.mp hy'τ0'
            have hρeq : ρ = PointedCone.hull ℝ ((s0 ∩ ↑γ) ∩ ↑ρ) :=
              hρface.eq_hull_inter_of_eq_hull hγeq
            have hηy'supp_ρ : ∀ w, ηy' w ≠ 0 → w ∈ s0 ∩ ↑ρ :=
              coord_supp_aux c s0 (s0 ∩ ↑ρ) hs0li Set.inter_subset_left y' ηy'
                (fun w hw => hηy'supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw)))
                hηy'pos hηy'sum (Submodule.span_mono (s := (s0 ∩ ↑γ) ∩ ↑ρ) (t := s0 ∩ ↑ρ) (fun w hw => ⟨hw.1.1, hw.2⟩)
                  (by rw [hρeq] at hy'ρ; exact hy'ρ))
            have hcoord_eq : ∀ w, ηg w = t' * ηv w + ηy' w := by
              intro w
              obtain ⟨ηsum, hηsumsupp, hηsumpos, hηsumsumm⟩ :=
                coord_lin_aux c s0 vc y' ηv ηy' (fun g hg => (hηv_supp_δ g hg).1) hηvpos hηvsum
                  (fun g hg => (hηy'supp_ρ g hg).1) hηy'pos hηy'sum t' ht'nn
              have hηsum_eq : ηsum = t' • ηv + ηy' := by
                apply coord_unique_aux c s0 hs0li
                · exact hηsumsupp
                · intro g hg
                  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hg
                  by_cases hv0 : ηv g = 0
                  · have : ηy' g ≠ 0 := by
                      rw [hv0, mul_zero, zero_add] at hg
                      exact hg
                    exact (hηy'supp_ρ g this).1
                  · exact (hηv_supp_δ g hv0).1
                · have h2 : (Finsupp.linearCombination ℝ id) (t' • ηv + ηy') = t' • vc + y' := by
                    rw [map_add, map_smul]
                    simp only [Finsupp.linearCombination_apply, id_eq]
                    rw [hηvsum, hηy'sum]
                  have h3 : (t' • ηv + ηy').sum (fun m r => r • m) = t' • vc + y' := by
                    simpa [Finsupp.linearCombination_apply] using h2
                  rw [hηsumsumm, h3]
              have hηgeq : ηg = ηsum := by
                apply coord_unique_aux c s0 hs0li ηg ηsum
                    (fun w hw => hηgsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw)))
                    hηsumsupp
                rw [hηgsum, hηsumsumm, ht'z, ← hgzz, add_comm]
              rw [hηgeq, hηsum_eq]
              simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
            have hηy'g : ηy' g = 0 := Finsupp.notMem_support_iff.mp
              (fun hmem => hgρ ((hηy'supp_ρ g (Finsupp.mem_support_iff.mp hmem)).2))
            have hcoordg : (1 : ℝ) = t' * ηv g := by
              have h1 := hcoord_eq g
              rw [hηgsingle, Finsupp.single_eq_same, hηy'g, add_zero] at h1
              exact h1
            by_cases hgδ : g ∈ s0 ∩ ↑δc
            · have hηvgpos : 0 < ηv g := hηv_pos g hgδ
              have ht'pos : 0 < t' := by
                have hne : t' ≠ 0 := by
                  intro h0
                  rw [h0, zero_mul] at hcoordg
                  exact one_ne_zero hcoordg
                exact lt_of_le_of_ne ht'nn (Ne.symm hne)
              by_cases hex : ∃ j ∈ s0 ∩ ↑δc, j ≠ g
              · obtain ⟨j, hjδ, hjneg⟩ := hex
                have hcoordj := hcoord_eq j
                have hηgj : ηg j = 0 := by
                  rw [hηgsingle, Finsupp.single_apply, if_neg (fun h => hjneg h.symm)]
                rw [hηgj] at hcoordj
                have hposj : 0 < ηv j := hηv_pos j hjδ
                nlinarith [hcoordj, mul_pos ht'pos hposj, hηy'pos j]
              · have hδleγ : δc ≤ γ := by
                  rw [hδeq]
                  apply Submodule.span_le.mpr
                  intro w hw
                  have hwg : w = g := by
                    by_contra hne
                    exact hex ⟨w, hw, hne⟩
                  rw [hwg]
                  exact hgγ.2
                exact hδγ' hδleγ
            · have hηvg0 : ηv g = 0 := by
                by_contra h0
                exact hgδ (hηv_supp_δ g h0)
              rw [hηvg0] at hcoordg
              simp at hcoordg
          exact hprel _ hσ''face (fun heq => hgσ'' (heq.symm ▸ hgσ')) hpσ''
        have hγfaceτ : γ.IsFaceOf τ :=
          (B.fan c).isFaceOf_of_le hτmem hγBmem (le_trans le_sup_left hστ)
        have hγeqτ : γ = PointedCone.hull ℝ (sτ ∩ ↑γ) :=
          hγfaceτ.eq_hull_inter_of_eq_hull hτeq.symm
        have hδleτ : δc ≤ τ := by
          have hinf : (δc ⊓ τ).IsFaceOf δc :=
            (B.fan c).inf_isFaceOf_left hδcmem hτmem
          have heq : δc ⊓ τ = δc := by
            by_contra hne
            exact hvcrel _ hinf hne ⟨hvcmem, hστ (Submodule.mem_sup_right (subset_hull (Set.mem_singleton vc)))⟩
          exact inf_eq_left.mp heq
        have hδfaceτ : δc.IsFaceOf τ :=
          (B.fan c).isFaceOf_of_le hτmem hδcmem hδleτ
        have hδeqτ : δc = PointedCone.hull ℝ (sτ ∩ ↑δc) :=
          hδfaceτ.eq_hull_inter_of_eq_hull hτeq.symm
        have hvcτ : vc ∈ τ := hστ (Submodule.mem_sup_right (subset_hull (Set.mem_singleton vc)))
        have hyτ : y ∈ τ := hστ (Submodule.mem_sup_left hyγ)
        have hyτ' : y ∈ PointedCone.hull ℝ sτ := hτeq.symm ▸ hyτ
        have hvcτ' : vc ∈ PointedCone.hull ℝ sτ := hτeq.symm ▸ hvcτ
        obtain ⟨ηyτ, hηyτsupp0, hηyτpos, hηyτsum⟩ := mem_hull_set.mp hyτ'
        obtain ⟨ηvc, hηvcsupp0, hηvcpos, hηvcsum⟩ := mem_hull_set.mp hvcτ'
        have hηyτ_supp : ∀ g, ηyτ g ≠ 0 → g ∈ sτ ∩ ↑γ :=
          coord_supp_aux c sτ (sτ ∩ ↑γ) hsτli Set.inter_subset_left y ηyτ
            (fun g hg => hηyτsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg)))
            hηyτpos hηyτsum (by rw [hγeqτ] at hyγ; exact hyγ)
        have hηvc_supp : ∀ g, ηvc g ≠ 0 → g ∈ sτ ∩ ↑δc :=
          coord_supp_aux c sτ (sτ ∩ ↑δc) hsτli Set.inter_subset_left vc ηvc
            (fun g hg => hηvcsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg)))
            hηvcpos hηvcsum (by rw [hδeqτ] at hvcmem; exact hvcmem)
        have hηyτ_pos : ∀ g ∈ sτ ∩ ↑γ, 0 < ηyτ g :=
          (ri_iff_aux c γ (sτ ∩ ↑γ) (hsτli.mono Set.inter_subset_left) hγeqτ y ηyτ
            hηyτ_supp hηyτpos hηyτsum).mp hy_ri_γ
        have hηvc_pos : ∀ g ∈ sτ ∩ ↑δc, 0 < ηvc g :=
          (ri_iff_aux c δc (sτ ∩ ↑δc) (hsτli.mono Set.inter_subset_left) hδeqτ vc ηvc
            hηvc_supp hηvcpos hηvcsum).mp hvcrel
        have hηpeq : ηp = t • ηvc + ηyτ := by
          apply coord_unique_aux c sτ hsτli ηp (t • ηvc + ηyτ) hηpsupp
          · intro g hg
            rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hg
            by_cases hv0 : ηvc g = 0
            · have : ηyτ g ≠ 0 := by
                rw [hv0, mul_zero, zero_add] at hg
                exact hg
              exact (hηyτ_supp g this).1
            · exact (hηvc_supp g hv0).1
          · have h2 : (Finsupp.linearCombination ℝ id) (t • ηvc + ηyτ) = t • vc + y := by
              rw [map_add, map_smul]
              simp only [Finsupp.linearCombination_apply, id_eq]
              rw [hηvcsum, hηyτsum]
            have h3 : (t • ηvc + ηyτ).sum (fun m r => r • m) = t • vc + y := by
              simpa [Finsupp.linearCombination_apply] using h2
            rw [hηpsum, h3, htz]
            exact hpzz.symm.trans (add_comm y z)
        have hηpval : ∀ g, ηp g = t * ηvc g + ηyτ g := by
          intro g
          rw [hηpeq]
          simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        apply sup_le
        · rw [hγeqτ, hFdef]
          exact Submodule.span_mono (fun g hg => ⟨hg.1, by
            rw [hηpval]
            have h1 := mul_nonneg htpos.le (hηvcpos g)
            have h2 := hηyτ_pos g hg
            linarith [h1, h2]⟩)
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
            (by
              have hδleF : δc ≤ F := by
                rw [hδeqτ, hFdef]
                exact Submodule.span_mono (fun g hg => ⟨hg.1, by
                  rw [hηpval]
                  have h1 := mul_pos htpos (hηvc_pos g hg)
                  have h2 := hηyτpos g
                  linarith [h1, h2]⟩)
              exact hδleF hvcmem)
    · have hσ'B : σ' ∈ (B.fan c).cones := by
        rw [← hunch c hc]
        exact hσ'mem
      exact hret σ' hσ'B hστ hpσ' hprel
  have hCgen : ∀ (c : K.Cell) (u : (K.rays c → ℝ) × ℝ),
      u = (0, -1) ∨ u = (0, 1) → ∀ (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ' ∈ (B' c).cones →
      (σ' ∈ fanBoundaryCones (B' c) u ↔
        ∃ σ ∈ fanBoundaryCones (B.fan c) u, σ' ≤ σ) := by
    intro c u hu σ' hσ'mem
    constructor
    · intro hσ'bd
      obtain ⟨-, p, hpσ', hprel, hvis'⟩ := mem_fanBoundaryCones.mp hσ'bd
      have hvisB : ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • u ∉ (B.fan c).support := by
        rw [(hfanB' c).1] at hvis'
        exact hvis'
      obtain ⟨τ, hτmem, hστ⟩ := hτchoice c σ' hσ'mem
      exact hsupp_le c u σ' hσ'mem τ hτmem hστ p hpσ' hprel hvisB
    · rintro ⟨σ, hσbd, hσ'σ⟩
      have hσmem : σ ∈ (B.fan c).cones := (mem_fanBoundaryCones.mp hσbd).1
      obtain ⟨sσ', hsσ'fin, hsσ'li, hσ'eq⟩ := (hfanB' c).2 σ' hσ'mem
      haveI : Fintype sσ' := hsσ'fin.fintype
      set η0 : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
        Finsupp.onFinset sσ'.toFinset (fun g => if g ∈ sσ' then (1 : ℝ) else 0)
          (fun a ha => by
            by_cases h : a ∈ sσ'
            · exact Set.mem_toFinset.mpr h
            · rw [if_neg h] at ha
              exact absurd rfl ha) with hη0def
      have hη0val : ∀ g, η0 g = if g ∈ sσ' then (1 : ℝ) else 0 := fun g => rfl
      have hη0supp : ∀ g, η0 g ≠ 0 → g ∈ sσ' := by
        intro g hg
        rw [hη0val] at hg
        by_contra hgs
        rw [if_neg hgs] at hg
        exact hg rfl
      have hη0pos : ∀ g, 0 ≤ η0 g := by
        intro g
        rw [hη0val]
        split_ifs
        · exact zero_le_one
        · exact le_refl 0
      set q := η0.sum (fun m r => r • m) with hqdef
      have hq : q ∈ σ' := by
        rw [← hσ'eq, hqdef]
        exact mem_hull_set.mpr ⟨η0,
          fun g hg => hη0supp g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)),
          hη0pos, rfl⟩
      have hqri : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          ρ.IsFaceOf σ' → ρ ≠ σ' → q ∉ ρ :=
        (ri_iff_aux c σ' sσ' hsσ'li hσ'eq.symm q η0 hη0supp hη0pos rfl).mpr (fun g hg => by
          rw [hη0val, if_pos hg]
          exact one_pos)
      obtain ⟨sσ, hsσfin, hsσli, hσeq⟩ := B.isSimplicial c σ hσmem
      have hqσ : q ∈ σ := hσ'σ hq
      have hqσ' : q ∈ PointedCone.hull ℝ sσ := hσeq.symm ▸ hqσ
      obtain ⟨ηq, hηqsupp0, hηqpos, hηqsum⟩ := mem_hull_set.mp hqσ'
      have hηqsupp : ∀ g, ηq g ≠ 0 → g ∈ sσ := fun g hg =>
        hηqsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
      set F := PointedCone.hull ℝ {g ∈ sσ | 0 < ηq g} with hFdef
      have hFface : F.IsFaceOf σ := by
        rw [hFdef, ← hσeq]
        exact isFaceOf_hull_of_subset hsσli (Set.sep_subset sσ _)
      have hFmem : F ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hσmem hFface
      have hqF : q ∈ F := by
        rw [hFdef, mem_hull_set]
        refine ⟨ηq, ?_, hηqpos, hηqsum⟩
        intro w hw
        have hwne : ηq w ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
        exact ⟨hηqsupp w hwne, lt_of_le_of_ne (hηqpos w) (Ne.symm hwne)⟩
      have hqriF : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          ρ.IsFaceOf F → ρ ≠ F → q ∉ ρ :=
        (ri_iff_aux c F {g ∈ sσ | 0 < ηq g} (hsσli.mono (Set.sep_subset sσ _)) hFdef q ηq
          (fun g hg => ⟨hηqsupp g hg, lt_of_le_of_ne (hηqpos g) (Ne.symm hg)⟩)
          hηqpos hηqsum).mpr (fun g hg => hg.2)
      have hFbd : F ∈ fanBoundaryCones (B.fan c) u := by
        rcases hu with rfl | rfl
        · exact B.lower_mem_of_isFaceOf c σ hσbd F hFface
        · exact B.upper_mem_of_isFaceOf c σ hσbd F hFface
      have hvis := star_boundary_vis_aux B c u hu F hFmem hFbd q hqF hqriF
      have hvis' : ∀ᶠ ε : ℝ in 𝓝[>] 0, q + ε • u ∉ (B' c).support := by
        rw [(hfanB' c).1]
        exact hvis
      exact mem_fanBoundaryCones.mpr ⟨hσ'mem, q, hq, hqri, hvis'⟩
  have hfaceC : ∀ (c : K.Cell) (u : (K.rays c → ℝ) × ℝ),
      u = (0, -1) ∨ u = (0, 1) → ∀ (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ ∈ fanBoundaryCones (B' c) u →
      ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf σ →
      τ ∈ fanBoundaryCones (B' c) u := by
    intro c u hu σ hσ τ hτ
    have hσmem : σ ∈ (B' c).cones := (mem_fanBoundaryCones.mp hσ).1
    have hτmem : τ ∈ (B' c).cones := (B' c).mem_of_isFaceOf hσmem hτ
    obtain ⟨σb, hσb, hσle⟩ := (hCgen c u hu σ hσmem).mp hσ
    exact (hCgen c u hu τ hτmem).mpr ⟨σb, hσb, hτ.le.trans hσle⟩
  have hmap_mono_pair : ∀ (d e : K.Cell)
      (f : ((K.rays e → ℝ) × ℝ) →ₗ[ℝ] ((K.rays d → ℝ) × ℝ))
      (σ τ : PointedCone ℝ ((K.rays e → ℝ) × ℝ)), σ ≤ τ → σ.map f ≤ τ.map f := by
    intro d e f σ τ hστ x hx
    obtain ⟨z, hzσ, hzx⟩ := PointedCone.mem_map.mp hx
    exact PointedCone.mem_map.mpr ⟨z, hστ hzσ, hzx⟩
  have hmap_mono_fst : ∀ (e : K.Cell)
      (σ τ : PointedCone ℝ ((K.rays e → ℝ) × ℝ)), σ ≤ τ →
      σ.map (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) ≤ τ.map (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) := by
    intro e σ τ hστ x hx
    obtain ⟨z, hzσ, hzx⟩ := PointedCone.mem_map.mp hx
    exact PointedCone.mem_map.mpr ⟨z, hστ hzσ, hzx⟩
  have hmap_hull_fst : ∀ (e : K.Cell) (s : Set ((K.rays e → ℝ) × ℝ)),
      (PointedCone.hull ℝ s).map (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) =
        PointedCone.hull ℝ ((LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s) := by
    intro e s
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := PointedCone.mem_map.mp hy
      obtain ⟨η, hηsupp0, hηpos, hηsum⟩ := mem_hull_set.mp hx
      rw [mem_hull_set]
      refine ⟨η.mapDomain (LinearMap.fst ℝ (K.rays e → ℝ) ℝ), ?_, ?_, ?_⟩
      · intro w hw
        have hwne : (η.mapDomain (LinearMap.fst ℝ (K.rays e → ℝ) ℝ)) w ≠ 0 :=
          Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
        rw [Finsupp.mapDomain_apply] at hwne
        by_contra hwt
        apply hwne
        apply Finset.sum_eq_zero
        intro a ha
        by_cases heq : (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) a = w
        · have has : a ∈ s := hηsupp0 (Finset.mem_coe.mpr ha)
          exact absurd (heq ▸ Set.mem_image_of_mem _ has) hwt
        · show (Finsupp.single ((LinearMap.fst ℝ (K.rays e → ℝ) ℝ) a) (η a)) w = 0
          rw [Finsupp.single_apply, if_neg heq]
      · intro w
        rw [Finsupp.mapDomain_apply]
        apply Finset.sum_nonneg
        intro a _
        show (0 : ℝ) ≤ (Finsupp.single ((LinearMap.fst ℝ (K.rays e → ℝ) ℝ) a) (η a)) w
        rw [Finsupp.single_apply]
        split_ifs
        · exact hηpos a
        · exact le_refl 0
      · rw [← hηsum, Finsupp.sum_mapDomain_index]
        · show η.sum (fun a b => b • (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) a) =
            (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) (η.sum (fun m r => r • m))
          simp only [Finsupp.sum, map_sum, map_smul]
        · intro a
          simp
        · intro a b₁ b₂
          simp [add_smul]
    · intro hy
      obtain ⟨η, hηsupp0, hηpos, hηsum⟩ := mem_hull_set.mp hy
      have hchoose : ∀ w ∈ (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s,
          ∃ g ∈ s, (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) g = w := fun w hw => hw
      choose g_of hg_of_mem hg_of_eq using hchoose
      set g_of' : (K.rays e → ℝ) → ((K.rays e → ℝ) × ℝ) :=
        fun w => if h : w ∈ (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s then g_of w h else 0
        with hgof'def
      have hgof'eq : ∀ w (hw : w ∈ (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s),
          g_of' w = g_of w hw := by
        intro w hw
        show (if h : w ∈ (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s then g_of w h else 0) = g_of w hw
        exact dif_pos hw
      set η' : ((K.rays e → ℝ) × ℝ) →₀ ℝ :=
        ∑ w ∈ η.support, Finsupp.single (g_of' w) (η w) with hη'def
      have hx' : (∑ w ∈ η.support, η w • g_of' w) ∈ PointedCone.hull ℝ s := by
        have hlc1 : (Finsupp.linearCombination ℝ id) η' =
            ∑ w ∈ η.support, η w • g_of' w := by
          rw [hη'def, map_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [Finsupp.linearCombination_single, id_eq]
        have hsum' : η'.sum (fun m r => r • m) = ∑ w ∈ η.support, η w • g_of' w := by
          simpa [Finsupp.linearCombination_apply] using hlc1
        rw [← hsum']
        refine mem_hull_set.mpr ⟨η', ?_, ?_, rfl⟩
        · intro x hx
          have hxne : η' x ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hx)
          have hex : ∃ w ∈ η.support, (Finsupp.single (g_of' w) (η w)) x ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            exact hxne (by rw [hη'def, Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero hcon)
          obtain ⟨w, hw, hne⟩ := hex
          rw [Finsupp.single_apply] at hne
          by_cases hgwx : g_of' w = x
          · have hws : w ∈ (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s :=
              hηsupp0 (Finset.mem_coe.mpr hw)
            rw [← hgwx, hgof'eq w hws]
            exact hg_of_mem w hws
          · rw [if_neg hgwx] at hne
            exact absurd rfl hne
        · intro x
          rw [hη'def, Finsupp.finsetSum_apply]
          apply Finset.sum_nonneg
          intro w _
          rw [Finsupp.single_apply]
          split_ifs
          · exact hηpos w
          · exact le_refl 0
      refine PointedCone.mem_map.mpr ⟨∑ w ∈ η.support, η w • g_of' w, hx', ?_⟩
      rw [map_sum, ← hηsum]
      show (∑ w ∈ η.support, (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) (η w • g_of' w)) =
        ∑ w ∈ η.support, η w • w
      apply Finset.sum_congr rfl
      intro w hw
      have hws : w ∈ (LinearMap.fst ℝ (K.rays e → ℝ) ℝ) '' s :=
        hηsupp0 (Finset.mem_coe.mpr hw)
      rw [map_smul, hgof'eq w hws, hg_of_eq w hws]
  have hvis_all : ∀ (c : K.Cell) (u : (K.rays c → ℝ) × ℝ),
      u = (0, -1) ∨ u = (0, 1) → ∀ (σold : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σold ∈ fanBoundaryCones (B.fan c) u →
      ∀ p ∈ σold, ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • u ∉ (B.fan c).support := by
    intro c u hu σold hσold p hp
    obtain ⟨sσ, hsσfin, hsσli, hσeq⟩ := B.isSimplicial c σold (mem_fanBoundaryCones.mp hσold).1
    have hp' : p ∈ PointedCone.hull ℝ sσ := hσeq.symm ▸ hp
    obtain ⟨ηp, hηpsupp0, hηppos, hηpsum⟩ := mem_hull_set.mp hp'
    have hηpsupp : ∀ g, ηp g ≠ 0 → g ∈ sσ := fun g hg =>
      hηpsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
    set F := PointedCone.hull ℝ {g ∈ sσ | 0 < ηp g} with hFdef
    have hFface : F.IsFaceOf σold := by
      rw [hFdef, ← hσeq]
      exact isFaceOf_hull_of_subset hsσli (Set.sep_subset sσ _)
    have hFmem : F ∈ (B.fan c).cones :=
      (B.fan c).mem_of_isFaceOf (mem_fanBoundaryCones.mp hσold).1 hFface
    have hpF : p ∈ F := by
      rw [hFdef, mem_hull_set]
      refine ⟨ηp, ?_, hηppos, hηpsum⟩
      intro w hw
      have hwne : ηp w ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
      exact ⟨hηpsupp w hwne, lt_of_le_of_ne (hηppos w) (Ne.symm hwne)⟩
    have hpriF : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        ρ.IsFaceOf F → ρ ≠ F → p ∉ ρ :=
      (ri_iff_aux c F {g ∈ sσ | 0 < ηp g} (hsσli.mono (Set.sep_subset sσ _)) hFdef p ηp
        (fun g hg => ⟨hηpsupp g hg, lt_of_le_of_ne (hηppos g) (Ne.symm hg)⟩)
        hηppos hηpsum).mpr (fun g hg => hg.2)
    have hFbd : F ∈ fanBoundaryCones (B.fan c) u := by
      rcases hu with rfl | rfl
      · exact B.lower_mem_of_isFaceOf c σold hσold F hFface
      · exact B.upper_mem_of_isFaceOf c σold hσold F hFface
    exact star_boundary_vis_aux B c u hu F hFmem hFbd p hpF hpriF
  have hρEτ_gen := @ρEτ_aux K
  have hEρτ_gen := @Eρτ_aux K
  have hri_ρ : ∀ (d e : K.Cell) (h : K.rays d ⊆ K.rays e)
      (σc : PointedCone ℝ ((K.rays e → ℝ) × ℝ)) (p : (K.rays e → ℝ) × ℝ),
      p ∈ σc →
      (∀ τ : PointedCone ℝ ((K.rays e → ℝ) × ℝ), τ.IsFaceOf σc → τ ≠ σc → p ∉ τ) →
      (∀ x ∈ σc, ∀ r : K.rays e, r.1 ∉ K.rays d → x.1 r = 0) →
      ∀ τ : PointedCone ℝ ((K.rays d → ℝ) × ℝ),
      τ.IsFaceOf (σc.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)) →
      τ ≠ σc.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) →
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) p ∉ τ := by
    intro d e h σc p hp hprel hover τ hτface hτne hρpτ
    have hEτface : (τ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)).IsFaceOf σc := by
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨y, hyτ, hxy⟩ := PointedCone.mem_map.mp hx
        obtain ⟨z, hzσc, hzy⟩ := PointedCone.mem_map.mp (hτface.le hyτ)
        rw [← hxy, ← hzy, hEρ d e h z (hover z hzσc)]
        exact hzσc
      · intro x y a hx hy ha hmem
        have h1 : (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) (a • x + y)) ∈ τ := by
          have h2 : (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) (a • x + y)) ∈
              (τ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id)).map
                ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) :=
            PointedCone.mem_map.mpr ⟨a • x + y, hmem, rfl⟩
          rwa [hρEτ_gen d e h τ] at h2
        have hρx : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) x ∈ τ := by
          apply hτface.mem_of_smul_add_mem (PointedCone.mem_map.mpr ⟨x, hx, rfl⟩)
            (PointedCone.mem_map.mpr ⟨y, hy, rfl⟩) ha
          rw [map_add, map_smul] at h1
          exact h1
        exact PointedCone.mem_map.mpr ⟨((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) x, hρx, hEρ d e h x (hover x hx)⟩
    have hEτne : (τ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)) ≠ σc := by
      intro heq
      exact hτne ((hρEτ_gen d e h τ).symm.trans (congrArg
        (fun Γ => Γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) heq))
    have hpEτ : p ∈ τ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) :=
      PointedCone.mem_map.mpr ⟨((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) p, hρpτ, hEρ d e h p (hover p hp)⟩
    exact hprel _ hEτface hEτne hpEτ
  have hri_E : ∀ (d e : K.Cell) (h : K.rays d ⊆ K.rays e)
      (σd : PointedCone ℝ ((K.rays d → ℝ) × ℝ)) (p : (K.rays d → ℝ) × ℝ),
      p ∈ σd →
      (∀ τ : PointedCone ℝ ((K.rays d → ℝ) × ℝ), τ.IsFaceOf σd → τ ≠ σd → p ∉ τ) →
      ∀ τ : PointedCone ℝ ((K.rays e → ℝ) × ℝ),
      τ.IsFaceOf (σd.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)) →
      τ ≠ σd.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) →
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) p ∉ τ := by
    intro d e h σd p hp hpreld τ hτface hτne hEpτ
    have hoverE : ∀ x ∈ σd.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id), ∀ r : K.rays e, r.1 ∉ K.rays d → x.1 r = 0 := by
      intro x hx r hr
      obtain ⟨w, -, hwx⟩ := PointedCone.mem_map.mp hx
      rw [← hwx]
      simp only [LinearMap.prodMap_apply, Function.ExtendByZero.linearMap_apply]
      have hnot : ¬ ∃ r₀ : K.rays d, Set.inclusion h r₀ = r := by
        rintro ⟨r₀, hr₀⟩
        apply hr
        have hval : r₀.1 = r.1 := congrArg Subtype.val hr₀
        rw [← hval]
        exact r₀.2
      simp [hnot]
    have hρτface : (τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)).IsFaceOf σd := by
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨y, hyτ, hxy⟩ := PointedCone.mem_map.mp hx
        obtain ⟨w, hwσd, hwy⟩ := PointedCone.mem_map.mp (hτface.le hyτ)
        rw [← hxy, ← hwy, hρE d e h w]
        exact hwσd
      · intro x y a hx hy ha hmem
        have h1 : (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) (a • x + y)) ∈ τ := by
          have h2 : (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) (a • x + y)) ∈
              (τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id)).map
                ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                  LinearMap.id) :=
            PointedCone.mem_map.mpr ⟨a • x + y, hmem, rfl⟩
          rwa [hEρτ_gen d e h τ (fun z hz => hoverE z (hτface.le hz))] at h2
        have hEx : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) x ∈ τ := by
          apply hτface.mem_of_smul_add_mem (PointedCone.mem_map.mpr ⟨x, hx, rfl⟩)
            (PointedCone.mem_map.mpr ⟨y, hy, rfl⟩) ha
          rw [map_add, map_smul] at h1
          exact h1
        exact PointedCone.mem_map.mpr
          ⟨((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) x, hEx, hρE d e h x⟩
    have hρτne : (τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)) ≠ σd := by
      intro heq
      exact hτne ((hEρτ_gen d e h τ (fun z hz => hoverE z (hτface.le hz))).symm.trans
        (congrArg (fun Γ => Γ.map ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion h)).prodMap LinearMap.id)) heq))
    have hpρτ : p ∈ τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) :=
      PointedCone.mem_map.mpr ⟨((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion h)).prodMap LinearMap.id) p, hEpτ, hρE d e h p⟩
    exact hpreld _ hρτface hρτne hpρτ
  have hBCgen : ∀ (e : K.Cell) (t : ℝ), t = -1 ∨ t = 1 → ∀ (d : K.Cell)
      (h : K.rays d ⊆ K.rays e), K.faceLE d e →
      fanBoundaryCones (B' d) (0, t) =
        (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) ''
          {σ | σ ∈ fanBoundaryCones (B' e) (0, t) ∧
            ∀ w ∈ σ, ∀ r : K.rays e, r.1 ∉ K.rays d → w.1 r = 0} := by
    intro e t ht d h hc
    have hu_e : ((0 : K.rays e → ℝ), t) = (0, -1) ∨ ((0 : K.rays e → ℝ), t) = (0, 1) := by
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hu_d : ((0 : K.rays d → ℝ), t) = (0, -1) ∨ ((0 : K.rays d → ℝ), t) = (0, 1) := by
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hEu : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) (0, t) = (0, t) := by
      simp [LinearMap.prodMap_apply]
    have hρu : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) (0, t) = (0, t) := by
      simp [LinearMap.prodMap_apply]
    ext σd
    constructor
    · intro hσdbd
      obtain ⟨σe, hσebd, hσdσe⟩ :=
        (hCgen d (0, t) hu_d σd (mem_fanBoundaryCones.mp hσdbd).1).mp hσdbd
      have hσemem : σe ∈ (B.fan d).cones := (mem_fanBoundaryCones.mp hσebd).1
      have hσeimg : σe ∈ (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)) ''
          {σ | σ ∈ (B.fan e).cones ∧ ∀ w ∈ σ, ∀ r : K.rays e, r.1 ∉ K.rays d → w.1 r = 0} := by
        rw [← B.face_compat e d h hc]
        exact hσemem
      obtain ⟨τe, ⟨hτemem, hτeover⟩, hρτe⟩ := hσeimg
      have hτeE : τe = σe.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) := by
        ext x
        constructor
        · intro hx
          refine PointedCone.mem_map.mpr ⟨((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) x, ?_, hEρ d e h x (hτeover x hx)⟩
          rw [← hρτe]
          exact PointedCone.mem_map.mpr ⟨x, hx, rfl⟩
        · intro hx
          obtain ⟨w, hwσe, hwx⟩ := PointedCone.mem_map.mp hx
          have hw2 : w ∈ τe.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) := by
            rwa [← hρτe] at hwσe
          obtain ⟨z, hzτe, hzw⟩ := PointedCone.mem_map.mp hw2
          rw [← hwx, ← hzw, hEρ d e h z (hτeover z hzτe)]
          exact hzτe
      obtain ⟨-, pd, hpσe, hprel_d, hpvis_d⟩ := mem_fanBoundaryCones.mp hσebd
      have hτebd : τe ∈ fanBoundaryCones (B.fan e) (0, t) := by
        refine mem_fanBoundaryCones.mpr ⟨hτemem,
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) pd,
          ?_, ?_, ?_⟩
        · rw [hτeE]
          exact PointedCone.mem_map.mpr ⟨pd, hpσe, rfl⟩
        · intro τ hτface hτne
          rw [hτeE] at hτface hτne
          exact hri_E d e h σe pd hpσe hprel_d τ hτface hτne
        · refine hpvis_d.mono (fun ε hεout hεin => hεout ?_)
          have hρsum : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
              ((((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) pd) + ε • (0, t)) = pd + ε • (0, t) := by
            rw [map_add, map_smul, hρE d e h pd, hρu]
          have hoverEp : ∀ r : K.rays e, r.1 ∉ K.rays d →
              ((((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) pd) + ε • (0, t)).1 r = 0 := by
            intro r hr
            have hnot : ¬ ∃ r₀ : K.rays d, Set.inclusion h r₀ = r := by
              rintro ⟨r₀, hr₀⟩
              apply hr
              have hval : r₀.1 = r.1 := congrArg Subtype.val hr₀
              rw [← hval]
              exact r₀.2
            simp only [Prod.fst_add, Prod.smul_fst, LinearMap.prodMap_apply,
              Function.ExtendByZero.linearMap_apply, smul_eq_mul]
            simp [hnot]
          have h1 := hsuppH d e h hc _ hεin hoverEp
          rwa [hρsum] at h1
      have hσdmem' : σd ∈ (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)) ''
          {σ | σ ∈ (B' e).cones ∧ ∀ w ∈ σ, ∀ r : K.rays e, r.1 ∉ K.rays d → w.1 r = 0} := by
        rw [← ConeComplex.Cobordism.star_face_compat hsub hδ hv_mem hv_rel hv_ne e d h hc]
        exact (mem_fanBoundaryCones.mp hσdbd).1
      obtain ⟨σ'_e, ⟨hσ'_emem, hσ'_eover⟩, hρσ'_e⟩ := hσdmem'
      have hσ'_eτe : σ'_e ≤ τe := by
        have hρσ'_e' : σ'_e.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) = σd := hρσ'_e
        have hρτe' : τe.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) = σe := hρτe
        have h1 : (σ'_e.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id)) ≤ τe.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) := by
          rw [hρσ'_e', hρτe']
          exact hσdσe
        have h2 := hmap_mono_pair e d ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion h)).prodMap LinearMap.id) _ _ h1
        rwa [hEρτ_gen d e h σ'_e hσ'_eover, hEρτ_gen d e h τe hτeover] at h2
      have hσ'_ebd : σ'_e ∈ fanBoundaryCones (B' e) (0, t) :=
        (hCgen e (0, t) hu_e σ'_e hσ'_emem).mpr ⟨τe, hτebd, hσ'_eτe⟩
      exact ⟨σ'_e, ⟨hσ'_ebd, hσ'_eover⟩, hρσ'_e⟩
    · intro hσdimg
      obtain ⟨σ'_e, ⟨hσ'ebd, hσ'_eover⟩, hρσ'_e⟩ := hσdimg
      have hσ'_emem : σ'_e ∈ (B' e).cones := (mem_fanBoundaryCones.mp hσ'ebd).1
      obtain ⟨-, pe, hpeσ'e, hperel_e, hpevis'_e⟩ := mem_fanBoundaryCones.mp hσ'ebd
      have hpevis : ∀ᶠ ε : ℝ in 𝓝[>] 0, pe + ε • (0, t) ∉ (B.fan e).support := by
        rwa [(hfanB' e).1] at hpevis'_e
      have hσdmem : σd ∈ (B' d).cones := by
        rw [← hρσ'_e, ConeComplex.Cobordism.star_face_compat hsub hδ hv_mem hv_rel hv_ne e d h hc]
        exact ⟨σ'_e, ⟨hσ'_emem, hσ'_eover⟩, rfl⟩
      have hρpe_ri : ∀ τ : PointedCone ℝ ((K.rays d → ℝ) × ℝ),
          τ.IsFaceOf σd → τ ≠ σd →
          ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) pe ∉ τ := by
        intro τ hτface hτne
        rw [← hρσ'_e] at hτface hτne
        exact hri_ρ d e h σ'_e pe hpeσ'e hperel_e hσ'_eover τ hτface hτne
      have hρpe_mem : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) pe ∈ σd := by
        have hρσ'_e' : σ'_e.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) = σd := hρσ'_e
        have h1 : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) pe ∈ σ'_e.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) := PointedCone.mem_map.mpr ⟨pe, hpeσ'e, rfl⟩
        rwa [hρσ'_e'] at h1
      have hρpe_vis : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) pe) + ε • (0, t) ∉ (B.fan d).support := by
        refine hpevis.mono (fun ε hεout hεin => hεout ?_)
        have h1 := hsuppE d e h hc _ hεin
        have heq : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) ((((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) pe) + ε • (0, t)) = pe + ε • (0, t) := by
          rw [map_add, map_smul, hEρ d e h pe (hσ'_eover pe hpeσ'e), hEu]
        rwa [heq] at h1
      have hρpe_vis' : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) pe) + ε • (0, t) ∉ (B' d).support := by
        rw [(hfanB' d).1]
        exact hρpe_vis
      exact mem_fanBoundaryCones.mpr ⟨hσdmem,
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) pe,
        hρpe_mem, hρpe_ri, hρpe_vis'⟩
  have hLexists_gen : ∀ (t : ℝ), t = -1 ∨ t = 1 → ∃ L : K.Subdivision, ∀ c, (L.fan c).cones =
        (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
          fanBoundaryCones (B' c) (0, t) := by
    intro t ht
    have hu_c : ∀ c : K.Cell,
        ((0 : K.rays c → ℝ), t) = (0, -1) ∨ ((0 : K.rays c → ℝ), t) = (0, 1) := by
      intro c
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨⟨fun c => ⟨(B.lower.fan c).lattice,
        (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
          fanBoundaryCones (B' c) (0, t), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun c => rfl⟩
    · exact Set.Finite.image _ ((B' c).finite_cones.subset
        (fun σ hσ => (mem_fanBoundaryCones.mp hσ).1))
    · intro σπ hσπ
      obtain ⟨σ', hσ'bd, rfl⟩ := hσπ
      refine ⟨?_, ?_⟩
      · exact TauCeti.Toric.IsLatticeRational.map (f := AddMonoidHom.fst _ _) (fun _ => rfl)
          ((B' c).isToricCone (mem_fanBoundaryCones.mp hσ'bd).1).rational
      · intro x hx hxne hnegx
        have hx' : x ∈ σ'.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := hx
        have hnegx' : -x ∈ σ'.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := hnegx
        obtain ⟨w, hwσ', hwx⟩ := PointedCone.mem_map.mp hx'
        obtain ⟨w2, hw2σ', hw2x⟩ := PointedCone.mem_map.mp hnegx'
        have hwS : w ∈ (B.fan c).support := by
          rw [← (hfanB' c).1]
          exact (B' c).subset_support (mem_fanBoundaryCones.mp hσ'bd).1 hwσ'
        have hw2S : w2 ∈ (B.fan c).support := by
          rw [← (hfanB' c).1]
          exact (B' c).subset_support (mem_fanBoundaryCones.mp hσ'bd).1 hw2σ'
        have hx0le : 0 ≤ x := by
          rw [← hwx]
          exact hπnn c w hwS
        have hxneg0le : 0 ≤ -x := by
          rw [← hw2x]
          exact hπnn c w2 hw2S
        exact hxne (funext fun r => le_antisymm (by
          have h1 := hxneg0le r
          simp only [Pi.neg_apply, Pi.zero_apply] at h1 ⊢
          linarith [h1]) (hx0le r))
    · intro σπ F' hσπ hF'face
      have hσπ' : σπ ∈ (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
          fanBoundaryCones (B' c) (0, t) := hσπ
      obtain ⟨σ', hσ'bd, rfl⟩ := hσπ'
      obtain ⟨s', hs'fin, hs'li, hσ'eq⟩ :=
        (hfanB' c).2 σ' (mem_fanBoundaryCones.mp hσ'bd).1
      have hπσ'eq : (σ'.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) =
          PointedCone.hull ℝ ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' s') := by
        rw [← hσ'eq]
        exact hmap_hull_fst c s'
      have hF'eq : F' = PointedCone.hull ℝ
          (((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' s') ∩ ↑F') :=
        hF'face.eq_hull_inter_of_eq_hull hπσ'eq
      set F := PointedCone.hull ℝ {g ∈ s' | (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g ∈ F'}
        with hFdef
      have hFface : F.IsFaceOf σ' := by
        rw [hFdef, ← hσ'eq]
        exact isFaceOf_hull_of_subset hs'li (Set.sep_subset s' _)
      have hFbd' : F ∈ fanBoundaryCones (B' c) (0, t) :=
        hfaceC c (0, t) (hu_c c) σ' hσ'bd F hFface
      have hπF : F.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = F' := by
        calc F.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
            = PointedCone.hull ℝ ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ''
                {g ∈ s' | (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g ∈ F'}) := by
              rw [hFdef]
              exact hmap_hull_fst c _
          _ = PointedCone.hull ℝ (((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' s') ∩ ↑F') := by
              congr 1
              ext y
              simp only [Set.mem_image, Set.mem_sep_iff, Set.mem_inter_iff]
              constructor
              · rintro ⟨g, ⟨hgs', hgF'⟩, rfl⟩
                exact ⟨⟨g, hgs', rfl⟩, hgF'⟩
              · rintro ⟨⟨g, hgs', rfl⟩, hgF'⟩
                exact ⟨g, ⟨hgs', hgF'⟩, rfl⟩
          _ = F' := hF'eq.symm
      exact ⟨F, hFbd', hπF⟩
    · intro σaπ σbπ hσaπ hσbπ
      have hσaπ' : σaπ ∈ (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
          fanBoundaryCones (B' c) (0, t) := hσaπ
      have hσbπ' : σbπ ∈ (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
          fanBoundaryCones (B' c) (0, t) := hσbπ
      obtain ⟨σa, hσabd, rfl⟩ := hσaπ'
      obtain ⟨σb, hσbbd, rfl⟩ := hσbπ'
      obtain ⟨σ1, hσ1bd, hσaσ1⟩ :=
        (hCgen c (0, t) (hu_c c) σa (mem_fanBoundaryCones.mp hσabd).1).mp hσabd
      obtain ⟨σ2, hσ2bd, hσbσ2⟩ :=
        (hCgen c (0, t) (hu_c c) σb (mem_fanBoundaryCones.mp hσbbd).1).mp hσbbd
      have heq : (σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ⊓
            (σb.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) =
          (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
        apply le_antisymm
        · intro y hy
          obtain ⟨p, hpσa, hpy⟩ := PointedCone.mem_map.mp hy.1
          obtain ⟨q, hqσb, hqy⟩ := PointedCone.mem_map.mp hy.2
          have hpS : p ∈ (B.fan c).support := by
            rw [← (hfanB' c).1]
            exact (B' c).subset_support (mem_fanBoundaryCones.mp hσabd).1 hpσa
          have hqS : q ∈ (B.fan c).support := by
            rw [← (hfanB' c).1]
            exact (B' c).subset_support (mem_fanBoundaryCones.mp hσbbd).1 hqσb
          have hy0 : 0 ≤ y := by
            rw [← hpy]
            exact hπnn c p hpS
          obtain ⟨A, Bd, -, hfib⟩ := B.fiber_segment c y hy0
          have hpq : p = q := by
            have hvisp := hvis_all c (0, t) (hu_c c) σ1 hσ1bd p (hσaσ1 hpσa)
            have hvisq := hvis_all c (0, t) (hu_c c) σ2 hσ2bd q (hσbσ2 hqσb)
            have hfibp : {t | (p.1, t) ∈ (B.fan c).support} = Set.Icc A Bd := by
              rw [show p.1 = y from hpy]
              exact hfib
            have hfibq : {t | (q.1, t) ∈ (B.fan c).support} = Set.Icc A Bd := by
              rw [show q.1 = y from hqy]
              exact hfib
            have hp2q2 : p.2 = q.2 := by
              rcases ht with rfl | rfl
              · rw [fiber_bot_aux B c p hpS hvisp A Bd hfibp,
                  fiber_bot_aux B c q hqS hvisq A Bd hfibq]
              · rw [fiber_top_aux B c p hpS hvisp A Bd hfibp,
                  fiber_top_aux B c q hqS hvisq A Bd hfibq]
            exact Prod.ext (by rw [show p.1 = y from hpy, show q.1 = y from hqy]) hp2q2
          exact PointedCone.mem_map.mpr ⟨p, ⟨hpσa, by rw [hpq]; exact hqσb⟩, hpy⟩
        · exact le_inf (hmap_mono_fst c _ _ inf_le_left) (hmap_mono_fst c _ _ inf_le_right)
      obtain ⟨sσa, hsσafin, hsσali, hσaeq⟩ :=
        (hfanB' c).2 σa (mem_fanBoundaryCones.mp hσabd).1
      haveI : Fintype sσa := hsσafin.fintype
      have hπσaeq : (σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) =
          PointedCone.hull ℝ ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa) := by
        rw [← hσaeq]
        exact hmap_hull_fst c sσa
      have hker : ∀ x ∈ Submodule.span ℝ sσa,
          (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) x = 0 → x = 0 := by
        intro x hxspan hxπ
        obtain ⟨η, hηsupp0, hηsum⟩ := (Submodule.mem_span_set).mp hxspan
        have hηsupp : ∀ g, η g ≠ 0 → g ∈ sσa := fun g hg =>
          hηsupp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hg))
        set ηplus : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
          Finsupp.onFinset η.support (fun g => max (η g) 0) (fun a ha => by
            by_contra hnr
            rw [Finsupp.notMem_support_iff.mp hnr] at ha
            simp at ha) with hηplusdef
        set ηminus : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
          Finsupp.onFinset η.support (fun g => max (-η g) 0) (fun a ha => by
            by_contra hnr
            rw [Finsupp.notMem_support_iff.mp hnr] at ha
            simp at ha) with hηminusdef
        have hηplusval : ∀ g, ηplus g = max (η g) 0 := fun g => rfl
        have hηminusval : ∀ g, ηminus g = max (-η g) 0 := fun g => rfl
        set xplus := ηplus.sum (fun m r => r • m) with hxplusdef
        set xminus := ηminus.sum (fun m r => r • m) with hxminusdef
        have hxplus_mem : xplus ∈ σa := by
          rw [← hσaeq, hxplusdef]
          refine mem_hull_set.mpr ⟨ηplus, ?_, ?_, rfl⟩
          · intro g hg
            have hg2 : ηplus g ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
            have hg3 : g ∈ η.support :=
              Finsupp.support_onFinset_subset (Finset.mem_coe.mp (Finsupp.mem_support_iff.mpr hg2))
            have hg4 : η g ≠ 0 := by
              intro h0
              rw [hηplusval, h0] at hg2
              simp at hg2
            exact hηsupp g hg4
          · intro g
            rw [hηplusval]
            exact le_max_right _ _
        have hxminus_mem : xminus ∈ σa := by
          rw [← hσaeq, hxminusdef]
          refine mem_hull_set.mpr ⟨ηminus, ?_, ?_, rfl⟩
          · intro g hg
            have hg2 : ηminus g ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
            have hg3 : g ∈ η.support :=
              Finsupp.support_onFinset_subset (Finset.mem_coe.mp (Finsupp.mem_support_iff.mpr hg2))
            have hg4 : η g ≠ 0 := by
              intro h0
              rw [hηminusval, h0] at hg2
              simp at hg2
            exact hηsupp g hg4
          · intro g
            rw [hηminusval]
            exact le_max_right _ _
        have hηdecomp : η = ηplus - ηminus := by
          ext g
          show η g = max (η g) 0 - max (-η g) 0
          by_cases h : 0 ≤ η g
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · have hlt : η g < 0 := lt_of_not_ge h
            rw [max_eq_right hlt.le, max_eq_left (by linarith [hlt]), zero_sub, neg_neg]
        have hxdecomp : x = xplus - xminus := by
          have hlcplus : (Finsupp.linearCombination ℝ id) ηplus = xplus := by
            simp only [hxplusdef, Finsupp.linearCombination_apply, id_eq]
          have hlcminus : (Finsupp.linearCombination ℝ id) ηminus = xminus := by
            simp only [hxminusdef, Finsupp.linearCombination_apply, id_eq]
          have h2 : (Finsupp.linearCombination ℝ id) (ηplus - ηminus) = xplus - xminus := by
            rw [map_sub, hlcplus, hlcminus]
          rw [← hηdecomp] at h2
          have hlcη : (Finsupp.linearCombination ℝ id) η = x := by
            simpa [Finsupp.linearCombination_apply] using hηsum
          rw [hlcη] at h2
          exact h2
        have hπeq : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) xminus =
            (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) xplus := by
          have h1 : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) xplus -
              (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) xminus = 0 := by
            rw [← map_sub, ← hxdecomp]
            exact hxπ
          exact (sub_eq_zero.mp h1).symm
        have hxplusS : xplus ∈ (B.fan c).support := by
          rw [← (hfanB' c).1]
          exact (B' c).subset_support (mem_fanBoundaryCones.mp hσabd).1 hxplus_mem
        have hxminusS : xminus ∈ (B.fan c).support := by
          rw [← (hfanB' c).1]
          exact (B' c).subset_support (mem_fanBoundaryCones.mp hσabd).1 hxminus_mem
        obtain ⟨A, Bd, -, hfib⟩ := B.fiber_segment c xplus.1 (hπnn c xplus hxplusS)
        have hx2eq : xplus.2 = xminus.2 := by
          have hvisplus := hvis_all c (0, t) (hu_c c) σ1 hσ1bd xplus (hσaσ1 hxplus_mem)
          have hvisminus := hvis_all c (0, t) (hu_c c) σ1 hσ1bd xminus (hσaσ1 hxminus_mem)
          have hfibplus : {t | (xplus.1, t) ∈ (B.fan c).support} = Set.Icc A Bd := hfib
          have hfibminus : {t | (xminus.1, t) ∈ (B.fan c).support} = Set.Icc A Bd := by
            rw [show xminus.1 = xplus.1 from hπeq]
            exact hfib
          rcases ht with rfl | rfl
          · rw [fiber_bot_aux B c xplus hxplusS hvisplus A Bd hfibplus,
              fiber_bot_aux B c xminus hxminusS hvisminus A Bd hfibminus]
          · rw [fiber_top_aux B c xplus hxplusS hvisplus A Bd hfibplus,
              fiber_top_aux B c xminus hxminusS hvisminus A Bd hfibminus]
        have hxeq : xplus = xminus := Prod.ext hπeq.symm hx2eq
        rw [hxdecomp, hxeq, sub_self]
      have hindepπ : LinearIndepOn ℝ id
          ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa) := by
        rw [linearIndepOn_iff]
        intro l hl hlc
        rw [Finsupp.mem_supported] at hl
        have hlsupp : ∀ w, l w ≠ 0 → w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa :=
          fun w hw => hl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw))
        set ηx : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
          Finsupp.onFinset sσa.toFinset
            (fun g => if g ∈ sσa then l ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) else 0)
            (fun a ha => by
              by_cases h : a ∈ sσa
              · exact Set.mem_toFinset.mpr h
              · rw [if_neg h] at ha
                exact absurd rfl ha) with hηxdef
        have hηxval : ∀ g, ηx g =
            if g ∈ sσa then l ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) else 0 := fun g => rfl
        have hηxsupp : ∀ g, ηx g ≠ 0 → g ∈ sσa := by
          intro g hg
          exact Set.mem_toFinset.mp
            (Finsupp.support_onFinset_subset (Finsupp.mem_support_iff.mpr hg))
        set x := ηx.sum (fun m r => r • m) with hxdef
        have hxspan : x ∈ Submodule.span ℝ sσa := by
          rw [hxdef]
          show (∑ g ∈ ηx.support, ηx g • g) ∈ Submodule.span ℝ sσa
          exact Submodule.sum_mem _ (fun g hg =>
            Submodule.smul_mem _ _ (Submodule.subset_span
              (hηxsupp g (Finsupp.mem_support_iff.mp hg))))
        have hπx0 : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) x = 0 := by
          have hπx : (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) x =
              ∑ g ∈ sσa.toFinset, l ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) •
                ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) := by
            rw [hxdef]
            show (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
                (∑ g ∈ ηx.support, ηx g • g) = _
            rw [map_sum]
            calc (∑ g ∈ ηx.support, (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) (ηx g • g))
                = ∑ g ∈ ηx.support, l ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) •
                    ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) := by
                  apply Finset.sum_congr rfl
                  intro g hg
                  rw [map_smul, hηxval, if_pos (hηxsupp g (Finsupp.mem_support_iff.mp hg))]
              _ = ∑ g ∈ sσa.toFinset, l ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) •
                    ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) := by
                  apply Finset.sum_subset
                  · intro g hg
                    exact Finsupp.support_onFinset_subset hg
                  · intro g hgT hg
                    have h1 : ηx g = 0 := Finsupp.notMem_support_iff.mp hg
                    rw [hηxval, if_pos (Set.mem_toFinset.mp hgT)] at h1
                    rw [h1, zero_smul]
          have hlsum0 : l.sum (fun m r => r • m) = 0 := by
            simpa [Finsupp.linearCombination_apply] using hlc
          rw [hπx]
          have hinj : ∀ g ∈ sσa.toFinset, ∀ g' ∈ sσa.toFinset,
              (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g =
                (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g' → g = g' := by
            intro g hg g' hg' hgg'
            have h1 : ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) (g - g')) = 0 := by
              rw [map_sub, hgg', sub_self]
            have h2 : g - g' ∈ Submodule.span ℝ sσa :=
              Submodule.sub_mem _ (Submodule.subset_span (Set.mem_toFinset.mp hg))
                (Submodule.subset_span (Set.mem_toFinset.mp hg'))
            exact sub_eq_zero.mp (hker (g - g') h2 h1)
          have hsumim : (∑ g ∈ sσa.toFinset, l ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g) •
                ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) g)) =
              ∑ w ∈ sσa.toFinset.image (LinearMap.fst ℝ (K.rays c → ℝ) ℝ), l w • w :=
            (Finset.sum_image (f := fun w => l w • w) (fun a ha b hb hab => hinj a ha b hb hab)).symm
          rw [hsumim]
          have hsub2 : l.support ⊆ sσa.toFinset.image (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
            intro w hw
            have hw2 : w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa :=
              hl (Finset.mem_coe.mpr hw)
            obtain ⟨g, hg, rfl⟩ := hw2
            exact Finset.mem_image.mpr ⟨g, Set.mem_toFinset.mpr hg, rfl⟩
          rw [← hlsum0]
          show (∑ w ∈ sσa.toFinset.image (LinearMap.fst ℝ (K.rays c → ℝ) ℝ), l w • w) =
            ∑ w ∈ l.support, l w • w
          refine Eq.symm (Finset.sum_subset hsub2 ?_)
          intro w _ hw
          rw [Finsupp.notMem_support_iff.mp hw, zero_smul]
        have hx0 : x = 0 := hker x hxspan hπx0
        have hηx0 : ηx = 0 := by
          apply eq_of_sum_eq_of_linearIndepOn hsσali
          · intro w hw
            exact hηxsupp w (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw))
          · intro w hw
            simp at hw
          · rw [← hxdef, hx0]
            simp [Finsupp.sum]
        ext w
        simp only [Finsupp.zero_apply]
        by_cases hw : w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa
        · obtain ⟨g, hg, rfl⟩ := hw
          have h1 : ηx g = 0 := by
            rw [hηx0]
            simp
          rw [hηxval, if_pos hg] at h1
          exact h1
        · by_contra hne
          exact hw (hlsupp w hne)
      have hcoordπ : ∀ y ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ),
          ∃ η : (K.rays c → ℝ) →₀ ℝ,
            (∀ w, η w ≠ 0 → w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa) ∧
            (∀ w, 0 ≤ η w) ∧ η.sum (fun m r => r • m) = y := by
        intro y hy
        obtain ⟨η, h0, hpos, hsum⟩ :=
          mem_hull_set.mp (show y ∈ PointedCone.hull ℝ
            ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa) from hπσaeq.symm ▸ hy)
        exact ⟨η, fun w hw => h0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hw)),
          hpos, hsum⟩
      choose ηπ hηπsupp hηπpos hηπsum using hcoordπ
      set T : Finset (K.rays c → ℝ) :=
        (sσa.toFinset.image (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).filter
          (fun w => w ∉ (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) with hTdef
      have hLtnn : ∀ (y : K.rays c → ℝ)
          (hy : y ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)),
          0 ≤ ∑ w ∈ T, ηπ y hy w :=
        fun y hy => Finset.sum_nonneg (fun w _ => hηπpos y hy w)
      have hLt_eq_zero_iff : ∀ (y : K.rays c → ℝ)
          (hy : y ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)),
          (∑ w ∈ T, ηπ y hy w) = 0 ↔
            ∀ w, ηπ y hy w ≠ 0 → w ∈ (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
        intro y hy
        constructor
        · intro h0 w hwne
          by_contra hwnot
          have hwT : w ∈ T := by
            rw [hTdef, Finset.mem_filter]
            refine ⟨?_, hwnot⟩
            have hw2 : w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa := hηπsupp y hy w hwne
            obtain ⟨g, hg, rfl⟩ := hw2
            exact Finset.mem_image.mpr ⟨g, Set.mem_toFinset.mpr hg, rfl⟩
          exact hwne ((Finset.sum_eq_zero_iff_of_nonneg
            (fun w _ => hηπpos y hy w)).mp h0 w hwT)
        · intro hsupp
          apply Finset.sum_eq_zero
          intro w hwT
          by_contra hne
          rw [hTdef] at hwT
          exact (Finset.mem_filter.mp hwT).2 (hsupp w hne)
      have hLtlin : ∀ (a : ℝ) (ha : 0 ≤ a) (x : K.rays c → ℝ)
          (hx : x ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) (z : K.rays c → ℝ)
          (hz : z ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)),
          (∑ w ∈ T, ηπ (a • x + z) (add_mem ((σa.map
            (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).smul_mem ha hx) hz) w) =
            a * (∑ w ∈ T, ηπ x hx w) + (∑ w ∈ T, ηπ z hz w) := by
        intro a ha x hx z hz
        have hmem : a • x + z ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :=
          add_mem ((σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).smul_mem ha hx) hz
        have hηeq : ηπ (a • x + z) hmem = a • ηπ x hx + ηπ z hz := by
          apply eq_of_sum_eq_of_linearIndepOn hindepπ
          · intro w hw
            exact hηπsupp _ _ w (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw))
          · intro w hw
            have hwne : (a • ηπ x hx + ηπ z hz) w ≠ 0 :=
              Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
            rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hwne
            by_cases hx0 : ηπ x hx w = 0
            · rw [hx0, mul_zero, zero_add] at hwne
              exact hηπsupp z hz w hwne
            · exact hηπsupp x hx w hx0
          · have h2 : (Finsupp.linearCombination ℝ id) (a • ηπ x hx + ηπ z hz) =
                a • x + z := by
              rw [map_add, map_smul]
              simp only [Finsupp.linearCombination_apply, id_eq]
              rw [hηπsum x hx, hηπsum z hz]
            have h3 : (a • ηπ x hx + ηπ z hz).sum (fun m r => r • m) = a • x + z := by
              simpa [Finsupp.linearCombination_apply] using h2
            rw [hηπsum (a • x + z) hmem, h3]
        calc (∑ w ∈ T, ηπ (a • x + z) (add_mem ((σa.map
              (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).smul_mem ha hx) hz) w)
            = ∑ w ∈ T, (a • ηπ x hx + ηπ z hz) w := by
              apply Finset.sum_congr rfl
              intro w _
              show ηπ (a • x + z) hmem w = (a • ηπ x hx + ηπ z hz) w
              rw [hηeq]
          _ = ∑ w ∈ T, (a * ηπ x hx w + ηπ z hz w) := by
              apply Finset.sum_congr rfl
              intro w _
              simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          _ = a * (∑ w ∈ T, ηπ x hx w) + (∑ w ∈ T, ηπ z hz w) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine ⟨inf_le_left, ?_⟩
      intro x z a hx hz ha hmem
      have hmemπ : a • x + z ∈ σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :=
        add_mem ((σa.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).smul_mem ha.le hx) hz
      have hLt0 : (∑ w ∈ T, ηπ (a • x + z) hmemπ w) = 0 := by
        apply (hLt_eq_zero_iff (a • x + z) hmemπ).mpr
        intro w hwne
        have hσainfface : (σa ⊓ σb).IsFaceOf σa :=
          (B' c).inf_isFaceOf_left (mem_fanBoundaryCones.mp hσabd).1
            (mem_fanBoundaryCones.mp hσbbd).1
        have hσainfeq : σa ⊓ σb =
            PointedCone.hull ℝ (sσa ∩ ↑(σa ⊓ σb)) :=
          hσainfface.eq_hull_inter_of_eq_hull hσaeq.symm
        have hπinf_eq : (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
            PointedCone.hull ℝ
              ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' (sσa ∩ ↑(σa ⊓ σb))) := by
          conv_lhs => rw [hσainfeq]
          exact hmap_hull_fst c _
        have hmemhull : a • x + z ∈ PointedCone.hull ℝ
            ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' (sσa ∩ ↑(σa ⊓ σb))) := by
          rw [← hπinf_eq]
          rwa [heq] at hmem
        obtain ⟨η', hη'supp0, hη'pos, hη'sum⟩ := mem_hull_set.mp hmemhull
        have hηeq : ηπ (a • x + z) hmemπ = η' := by
          apply eq_of_sum_eq_of_linearIndepOn hindepπ
          · intro w hw
            exact hηπsupp _ _ w (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw))
          · intro w hw
            have hw2 : w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' (sσa ∩ ↑(σa ⊓ σb)) :=
              hη'supp0 hw
            obtain ⟨g, hg, rfl⟩ := hw2
            exact Set.mem_image_of_mem _ hg.1
          · rw [hηπsum (a • x + z) hmemπ, hη'sum]
        have hwmem : w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' (sσa ∩ ↑(σa ⊓ σb)) := by
          have h1 : η' w ≠ 0 := by
            rw [← hηeq]
            exact hwne
          exact hη'supp0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr h1))
        obtain ⟨g, hg, rfl⟩ := hwmem
        exact PointedCone.mem_map.mpr ⟨g, hg.2, rfl⟩
      have hLtx0 : (∑ w ∈ T, ηπ x hx w) = 0 := by
        by_contra hne
        have hpos : 0 < ∑ w ∈ T, ηπ x hx w :=
          lt_of_le_of_ne (hLtnn x hx) (Ne.symm hne)
        have hlin := hLtlin a ha.le x hx z hz
        linarith [hLt0, hlin, mul_pos ha hpos, hLtnn z hz]
      have hsuppx : ∀ w, ηπ x hx w ≠ 0 →
          w ∈ (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) :=
        (hLt_eq_zero_iff x hx).mp hLtx0
      have hxmem : x ∈ (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
        have hσainfface : (σa ⊓ σb).IsFaceOf σa :=
          (B' c).inf_isFaceOf_left (mem_fanBoundaryCones.mp hσabd).1
            (mem_fanBoundaryCones.mp hσbbd).1
        have hσainfeq : σa ⊓ σb =
            PointedCone.hull ℝ (sσa ∩ ↑(σa ⊓ σb)) :=
          hσainfface.eq_hull_inter_of_eq_hull hσaeq.symm
        have hπinf_eq : (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
            PointedCone.hull ℝ
              ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' (sσa ∩ ↑(σa ⊓ σb))) := by
          conv_lhs => rw [hσainfeq]
          exact hmap_hull_fst c _
        rw [hπinf_eq]
        refine mem_hull_set.mpr ⟨ηπ x hx, ?_, hηπpos x hx, hηπsum x hx⟩
        intro w hw
        have hwne : ηπ x hx w ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
        have hwπ : w ∈ (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) '' sσa :=
          hηπsupp x hx w hwne
        have hw2 : w ∈ (σa ⊓ σb).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := hsuppx w hwne
        obtain ⟨g, hg, rfl⟩ := hwπ
        obtain ⟨q, hq, hqeq⟩ := PointedCone.mem_map.mp hw2
        have hgq : g = q := by
          have h1 : ((LinearMap.fst ℝ (K.rays c → ℝ) ℝ) (g - q)) = 0 := by
            rw [map_sub, hqeq, sub_self]
          have hqspan : q ∈ Submodule.span ℝ sσa := by
            have h1 : q ∈ PointedCone.hull ℝ sσa := by
              rw [hσaeq]
              exact (Submodule.mem_inf.mp hq).1
            obtain ⟨ηq, hηqsupp0, -, hηqsum⟩ := mem_hull_set.mp h1
            rw [← hηqsum]
            show (∑ g ∈ ηq.support, ηq g • g) ∈ Submodule.span ℝ sσa
            exact Submodule.sum_mem _ (fun g hg => Submodule.smul_mem _ _
              (Submodule.subset_span (hηqsupp0 (Finset.mem_coe.mpr hg))))
          have h2 : g - q ∈ Submodule.span ℝ sσa :=
            Submodule.sub_mem _ (Submodule.subset_span hg) hqspan
          exact sub_eq_zero.mp (hker (g - q) h2 h1)
        exact Set.mem_image_of_mem _ ⟨hg, by rw [hgq]; exact hq⟩
      rw [heq]
      exact hxmem
    · intro c
      ext w
      constructor
      · intro hw
        rw [TauCeti.Toric.Fan.mem_support] at hw
        obtain ⟨κ, hκcones, hwκ⟩ := hw
        obtain ⟨σ', hσ'bd, rfl⟩ := hκcones
        obtain ⟨p, hpσ', hpw⟩ := PointedCone.mem_map.mp hwκ
        have hpS : p ∈ (B.fan c).support := by
          rw [← (hfanB' c).1]
          exact (B' c).subset_support (mem_fanBoundaryCones.mp hσ'bd).1 hpσ'
        rw [← hpw]
        exact (PointedCone.mem_positive ℝ _).mpr (hπnn c p hpS)
      · intro hwpos
        have hw0 : 0 ≤ w := (PointedCone.mem_positive ℝ _).mp hwpos
        obtain ⟨A, Bd, hAB, hfib⟩ := B.fiber_segment c w hw0
        rcases ht with rfl | rfl
        · have hrS : (w, A) ∈ (B.fan c).support := by
            have h : A ∈ {t | (w, t) ∈ (B.fan c).support} := by
              rw [hfib]
              exact ⟨le_refl _, hAB⟩
            exact h
          have hrS' : (w, A) ∈ (B' c).support := by
            rw [(hfanB' c).1]
            exact hrS
          obtain ⟨σmin, hσminmem, hrσmin, hmin⟩ := hmin_coneB' c (w, A) hrS'
          have hri_r : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
              ρ.IsFaceOf σmin → ρ ≠ σmin → (w, A) ∉ ρ := by
            intro ρ hρface hρne hrρ
            exact hρne (le_antisymm hρface.le
              (hmin ρ ((B' c).mem_of_isFaceOf hσminmem hρface) hrρ))
          have hvis_r : ∀ᶠ ε : ℝ in 𝓝[>] 0, (w, A) + ε • (0, -1) ∉ (B.fan c).support := by
            filter_upwards [self_mem_nhdsWithin] with ε hεpos hmem
            have hpoint : (w, A) + ε • (0, -1) = (w, A - ε) := by
              ext <;> simp [smul_eq_mul] <;> ring
            rw [hpoint] at hmem
            have h2 : A - ε ∈ {t | (w, t) ∈ (B.fan c).support} := hmem
            rw [hfib] at h2
            have hεpos' : 0 < ε := hεpos
            linarith [h2.1, hεpos']
          obtain ⟨τ, hτmem, hσminτ⟩ := hτchoice c σmin hσminmem
          have hσminbd : σmin ∈ fanBoundaryCones (B' c) (0, -1) :=
            (hCgen c (0, -1) (hu_c c) σmin hσminmem).mpr
              (hsupp_le c (0, -1) σmin hσminmem τ hτmem hσminτ (w, A) hrσmin hri_r hvis_r)
          apply (TauCeti.Toric.Fan.mem_support _).mpr
          exact ⟨σmin.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ), ⟨σmin, hσminbd, rfl⟩,
            PointedCone.mem_map.mpr ⟨(w, A), hrσmin, rfl⟩⟩
        · have hrS : (w, Bd) ∈ (B.fan c).support := by
            have h : Bd ∈ {t | (w, t) ∈ (B.fan c).support} := by
              rw [hfib]
              exact ⟨hAB, le_refl _⟩
            exact h
          have hrS' : (w, Bd) ∈ (B' c).support := by
            rw [(hfanB' c).1]
            exact hrS
          obtain ⟨σmin, hσminmem, hrσmin, hmin⟩ := hmin_coneB' c (w, Bd) hrS'
          have hri_r : ∀ ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
              ρ.IsFaceOf σmin → ρ ≠ σmin → (w, Bd) ∉ ρ := by
            intro ρ hρface hρne hrρ
            exact hρne (le_antisymm hρface.le
              (hmin ρ ((B' c).mem_of_isFaceOf hσminmem hρface) hrρ))
          have hvis_r : ∀ᶠ ε : ℝ in 𝓝[>] 0, (w, Bd) + ε • (0, 1) ∉ (B.fan c).support := by
            filter_upwards [self_mem_nhdsWithin] with ε hεpos hmem
            have hpoint : (w, Bd) + ε • (0, 1) = (w, Bd + ε) := by
              ext <;> simp [smul_eq_mul]
            rw [hpoint] at hmem
            have h2 : Bd + ε ∈ {t | (w, t) ∈ (B.fan c).support} := hmem
            rw [hfib] at h2
            have hεpos' : 0 < ε := hεpos
            linarith [h2.2, hεpos']
          obtain ⟨τ, hτmem, hσminτ⟩ := hτchoice c σmin hσminmem
          have hσminbd : σmin ∈ fanBoundaryCones (B' c) (0, 1) :=
            (hCgen c (0, 1) (hu_c c) σmin hσminmem).mpr
              (hsupp_le c (0, 1) σmin hσminmem τ hτmem hσminτ (w, Bd) hrσmin hri_r hvis_r)
          apply (TauCeti.Toric.Fan.mem_support _).mpr
          exact ⟨σmin.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ), ⟨σmin, hσminbd, rfl⟩,
            PointedCone.mem_map.mpr ⟨(w, Bd), hrσmin, rfl⟩⟩
    · intro c d h hc
      have hBC := hBCgen c t ht d h hc
      calc ((fun σ => σ.map (LinearMap.fst ℝ (K.rays d → ℝ) ℝ)) ''
            fanBoundaryCones (B' d) (0, t))
          = (fun σ => σ.map (LinearMap.fst ℝ (K.rays d → ℝ) ℝ)) ''
              ((fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id)) '' {σ | σ ∈ fanBoundaryCones (B' c) (0, t) ∧
                ∀ w ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0}) := by rw [hBC]
        _ = ((fun σ => σ.map (LinearMap.fst ℝ (K.rays d → ℝ) ℝ)) ∘
              (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id))) ''
              {σ | σ ∈ fanBoundaryCones (B' c) (0, t) ∧
                ∀ w ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0} :=
            Set.image_image _ _ _
        _ = ((fun σ => σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) ∘
              (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))) ''
              {σ | σ ∈ fanBoundaryCones (B' c) (0, t) ∧
                ∀ w ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0} := by
            have hfun : (fun σ : PointedCone ℝ ((K.rays d → ℝ) × ℝ) =>
                σ.map (LinearMap.fst ℝ (K.rays d → ℝ) ℝ)) ∘
                (fun σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
                σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                  LinearMap.id)) =
                (fun σ : PointedCone ℝ (K.rays c → ℝ) =>
                σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) ∘
                (fun σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
                σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) := by
              funext σ
              simp only [Function.comp_apply]
              rw [PointedCone.map_map, PointedCone.map_map]
              try congr 1
              try exact LinearMap.ext fun x => rfl
            rw [hfun]
        _ = (fun σ => σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) ''
              ((fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
                {σ | σ ∈ fanBoundaryCones (B' c) (0, t) ∧
                  ∀ w ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0}) :=
            (Set.image_image (fun σ : PointedCone ℝ (K.rays c → ℝ) =>
                σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)))
              (fun σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
                σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) _).symm
        _ = (fun σ => σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) ''
              {σ | σ ∈ (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
                  fanBoundaryCones (B' c) (0, t) ∧
                ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0} := by
            congr 1
            ext σπ
            simp only [Set.mem_image, Set.mem_setOf_eq]
            constructor
            · rintro ⟨σc, ⟨hσcbd, hover⟩, rfl⟩
              refine ⟨⟨σc, hσcbd, rfl⟩, fun w hw r hr => ?_⟩
              obtain ⟨x, hxσc, hxw⟩ := PointedCone.mem_map.mp hw
              rw [← hxw]
              exact hover x hxσc r hr
            · rintro ⟨⟨σc, hσcbd, rfl⟩, hvan⟩
              exact ⟨σc, ⟨hσcbd, fun x hx r hr =>
                hvan (x.1) (PointedCone.mem_map.mpr ⟨x, hx, rfl⟩) r hr⟩, rfl⟩
  refine ⟨fun c σ hσ τ hτ => hfaceC c (0, -1) (Or.inl rfl) σ hσ τ hτ,
    fun c σ hσ τ hτ => hfaceC c (0, 1) (Or.inr rfl) σ hσ τ hτ,
    hLexists_gen (-1) (Or.inl rfl), hLexists_gen (1) (Or.inr rfl)⟩

end HodgeAtoms

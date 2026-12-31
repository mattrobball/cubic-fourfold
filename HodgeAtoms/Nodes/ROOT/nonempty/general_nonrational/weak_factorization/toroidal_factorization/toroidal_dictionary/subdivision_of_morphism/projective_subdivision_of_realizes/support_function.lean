module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# A support function from exponents on the cones

Let `Δ` be a subdivision of a regular cone complex, and let `n c u` be a natural number attached to
each cell `c` and each vector `u` of natural numbers on the rays of `c`, compatible with faces.
Suppose that on each cone of the fan of `c` some multiple of `n c` is the restriction of a linear
form with natural coefficients, and is strictly smaller than that form off the cone. Then `Δ` is
projective: the support function is minus `n`.
-/

public section

namespace HodgeAtoms

universe u

/-- The support function built from the linear forms of the cones. `S` is a finite set of vectors
closed enough to generate every cone, and `b σ` is the linear form of `σ`. -/
private theorem exists_supportValue {V ι : Type*} [Fintype ι] {N : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : TauCeti.Toric.Fan i)
    (emb : (ι → ℕ) → V) (U : Finset (ι → ℕ)) (n : (ι → ℕ) → ℕ) (M : ℕ)
    (L : Φ.cones → V →ₗ[ℝ] ℝ)
    (hL : ∀ σ : Φ.cones, ∀ u ∈ U,
      L σ (emb u) ≤ -((M : ℝ) * n u) ∧ (L σ (emb u) = -((M : ℝ) * n u) ↔ emb u ∈ σ.1))
    (τ : Φ.cones) (T : Finset (ι → ℕ)) (hTU : T ⊆ U) (hTτ : ∀ u ∈ T, emb u ∈ τ.1)
    (l : (ι → ℕ) → ℝ) (hl : ∀ u ∈ T, 0 ≤ l u) :
    (∀ σ : Φ.cones, L σ (∑ u ∈ T, l u • emb u) ≤ ∑ u ∈ T, l u * -((M : ℝ) * n u)) ∧
      ∀ σ : Φ.cones, (L σ (∑ u ∈ T, l u • emb u) = ∑ u ∈ T, l u * -((M : ℝ) * n u) ↔
        ∑ u ∈ T, l u • emb u ∈ σ.1) := by
  have hsum (σ : Φ.cones) :
      L σ (∑ u ∈ T, l u • emb u) = ∑ u ∈ T, l u * L σ (emb u) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  have hle (σ : Φ.cones) : ∀ u ∈ T, l u * L σ (emb u) ≤ l u * -((M : ℝ) * n u) :=
    fun u hu => mul_le_mul_of_nonneg_left (hL σ u (hTU hu)).1 (hl u hu)
  refine ⟨fun σ => (hsum σ).trans_le (Finset.sum_le_sum (hle σ)), fun σ => ?_⟩
  rw [hsum, Finset.sum_eq_sum_iff_of_le (hle σ)]
  constructor
  · intro h
    refine Submodule.sum_mem (σ.1 : Submodule NNReal V) fun u hu => ?_
    rcases (hl u hu).lt_or_eq with hpos | hzero
    · have hu' : emb u ∈ σ.1 := (hL σ u (hTU hu)).2.1 (mul_left_cancel₀ hpos.ne' (h u hu))
      exact PointedCone.smul_mem σ.1 hpos.le hu'
    · rw [← hzero, zero_smul]
      exact zero_mem _
  · intro h u hu
    rcases (hl u hu).lt_or_eq with hpos | hzero
    · have hface : (τ.1 ⊓ σ.1).IsFaceOf τ.1 := Φ.inf_isFaceOf_left τ.2 σ.2
      have hmem : ∑ v : T, l v.1 • emb v.1 ∈ τ.1 ⊓ σ.1 := by
        rw [Finset.sum_coe_sort T fun v => l v • emb v]
        refine ⟨?_, h⟩
        exact Submodule.sum_mem (τ.1 : Submodule NNReal V) fun v hv =>
          PointedCone.smul_mem τ.1 (hl v hv) (hTτ v hv)
      have := hface.mem_of_sum_smul_mem (f := fun v : T => emb v.1) (c := fun v : T => l v.1)
        (fun v => hTτ v.1 v.2) (fun v => hl v.1 v.2) hmem ⟨u, hu⟩ hpos
      rw [(hL σ u (hTU hu)).2.2 this.2]
    · rw [← hzero, zero_mul, zero_mul]

/-- A subdivision of a regular cone complex is projective if there is a face-compatible system of
values `n c u` on the integral vectors of the cells which on every cone agrees, up to a positive
multiple, with a linear form with natural coefficients that exceeds it off the cone. -/
@[blueprint "HodgeAtoms.ConeComplex.Subdivision.isProjective_of_exists_exponent"]
theorem ConeComplex.Subdivision.isProjective_of_exists_exponent {K : ConeComplex.{u}}
    (Δ : K.Subdivision) (n : ∀ c : K.Cell, (K.rays c → ℕ) → ℕ)
    (hface : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c → ∀ u : K.rays c → ℕ,
      (∀ r : K.rays c, r.1 ∉ K.rays d → u r = 0) → n c u = n d (u ∘ Set.inclusion h))
    (hexp : ∀ (c : K.Cell) [Fintype (K.rays c)] (U : Finset (K.rays c → ℕ)),
      ∀ σ ∈ (Δ.fan c).cones, ∃ N : ℕ, 0 < N ∧ ∃ a : K.rays c → ℕ, ∀ u ∈ U,
        N * n c u ≤ ∑ r, a r * u r ∧
          (∑ r, a r * u r = N * n c u ↔ (fun r => (u r : ℝ)) ∈ σ)) :
    Δ.IsProjective := by
  classical
  have : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  have : Finite K.Ray := K.isRegular.finite_ray
  let : Fintype K.Cell := Fintype.ofFinite _
  let : Fintype K.Ray := Fintype.ofFinite _
  let emb (c : K.Cell) (u : K.rays c → ℕ) : K.rays c → ℝ := fun r => (u r : ℝ)
  let : ∀ c, Fintype (Δ.fan c).cones := fun c => (Δ.fan c).finite_cones.fintype
  have hsupp (c : K.Cell) (v : K.rays c → ℝ) (hv : 0 ≤ v) : ∃ τ : (Δ.fan c).cones, v ∈ τ.1 := by
    have hmem : v ∈ (Δ.fan c).support := by
      rw [Δ.support_eq c]
      exact hv
    obtain ⟨σ, hσ, h⟩ := (Δ.fan c).mem_support.1 hmem
    exact ⟨⟨σ, hσ⟩, h⟩
  -- integral generators of every cone
  have hgen (c : K.Cell) (σ : (Δ.fan c).cones) : ∃ S : Finset (K.rays c → ℕ),
      σ.1 = PointedCone.hull ℝ (emb c '' (S : Set (K.rays c → ℕ))) := by
    obtain ⟨s, hs⟩ := TauCeti.Toric.isLatticeRational_iff.1 ((Δ.fan c).isToricCone σ.2).rational
    refine ⟨s.image fun m r => (m r).toNat, ?_⟩
    have himage : emb c '' ((s.image fun m r => (m r).toNat : Finset (K.rays c → ℕ)) :
        Set (K.rays c → ℕ)) = K.cellLattice c '' (s : Set (K.rays c → ℤ)) := by
      rw [Finset.coe_image, Set.image_image]
      refine Set.image_congr fun m hm => ?_
      have hmσ : K.cellLattice c m ∈ σ.1 := by
        rw [hs]
        exact PointedCone.subset_hull (Set.mem_image_of_mem _ hm)
      have hpos : K.cellLattice c m ∈ (Δ.fan c).support :=
        (Δ.fan c).mem_support.2 ⟨σ.1, σ.2, hmσ⟩
      rw [Δ.support_eq c] at hpos
      funext r
      have h0 : (0 : ℝ) ≤ (m r : ℝ) := hpos r
      have h0' : 0 ≤ m r := by exact_mod_cast h0
      change (((m r).toNat : ℕ) : ℝ) = (m r : ℝ)
      exact_mod_cast Int.toNat_of_nonneg h0'
    rw [himage, ← hs]
  choose gen hgen using hgen
  have hgenmem (c : K.Cell) (σ : (Δ.fan c).cones) : ∀ u ∈ gen c σ, emb c u ∈ σ.1 := by
    intro u hu
    have h : emb c u ∈ PointedCone.hull ℝ (emb c '' (gen c σ : Set (K.rays c → ℕ))) :=
      PointedCone.subset_hull (Set.mem_image_of_mem _ hu)
    rwa [← hgen c σ] at h
  -- a finite set of vectors on all the rays, and its restrictions to the cells
  let ext (c : K.Cell) (u : K.rays c → ℕ) : K.Ray → ℕ :=
    fun r => if h : r ∈ K.rays c then u ⟨r, h⟩ else 0
  let G : Finset (K.Ray → ℕ) := Finset.univ.biUnion fun c =>
    (Finset.univ : Finset (Δ.fan c).cones).biUnion fun σ => (gen c σ).image (ext c)
  let U (c : K.Cell) : Finset (K.rays c → ℕ) :=
    (G.filter fun g => ∀ r, r ∉ K.rays c → g r = 0).image fun g r => g r.1
  have hgenU (c : K.Cell) (σ : (Δ.fan c).cones) : gen c σ ⊆ U c := by
    intro u hu
    refine Finset.mem_image.2 ⟨ext c u, Finset.mem_filter.2 ⟨?_, fun r hr => dite_eq_right hr⟩, ?_⟩
    · exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨σ, Finset.mem_univ _, Finset.mem_image_of_mem _ hu⟩⟩
    · funext r
      exact dite_eq_left r.2
  have hUface (c d : K.Cell) (h : K.rays d ⊆ K.rays c) (u : K.rays c → ℕ) (hu : u ∈ U c)
      (hu0 : ∀ r : K.rays c, r.1 ∉ K.rays d → u r = 0) : u ∘ Set.inclusion h ∈ U d := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨hgG, hgc⟩ := Finset.mem_filter.1 hg
    refine Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hgG, fun r hr => ?_⟩, rfl⟩
    by_cases hrc : r ∈ K.rays c
    · exact hu0 ⟨r, hrc⟩ hr
    · exact hgc r hrc
  -- one positive multiple for all cones
  have hexp' (i : Σ c : K.Cell, (Δ.fan c).cones) : ∃ N : ℕ, 0 < N ∧ ∃ a : K.rays i.1 → ℕ,
      ∀ u ∈ U i.1, N * n i.1 u ≤ ∑ r, a r * u r ∧
        (∑ r, a r * u r = N * n i.1 u ↔ emb i.1 u ∈ i.2.1) :=
    hexp i.1 (U i.1) i.2.1 i.2.2
  choose N hN a ha using hexp'
  let M : ℕ := ∏ i, N i
  have hdvd (i : Σ c : K.Cell, (Δ.fan c).cones) : N i ∣ M :=
    Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  have hM : 0 < M := Finset.prod_pos fun i _ => hN i
  let b (c : K.Cell) (σ : (Δ.fan c).cones) (r : K.rays c) : ℕ := M / N ⟨c, σ⟩ * a ⟨c, σ⟩ r
  let L (c : K.Cell) (σ : (Δ.fan c).cones) : (K.rays c → ℝ) →ₗ[ℝ] ℝ :=
    -∑ r, (b c σ r : ℝ) • LinearMap.proj r
  have hLapply (c : K.Cell) (σ : (Δ.fan c).cones) (v : K.rays c → ℝ) :
      L c σ v = -∑ r, (b c σ r : ℝ) * v r := by
    simp [L]
  have hL (c : K.Cell) (σ : (Δ.fan c).cones) : ∀ u ∈ U c,
      L c σ (emb c u) ≤ -((M : ℝ) * n c u) ∧
        (L c σ (emb c u) = -((M : ℝ) * n c u) ↔ emb c u ∈ σ.1) := by
    intro u hu
    have hk : 0 < M / N ⟨c, σ⟩ := Nat.div_pos (Nat.le_of_dvd hM (hdvd _)) (hN _)
    have hsum : ∑ r, b c σ r * u r = M / N ⟨c, σ⟩ * ∑ r, a ⟨c, σ⟩ r * u r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
    have hMn : M * n c u = M / N ⟨c, σ⟩ * (N ⟨c, σ⟩ * n c u) := by
      rw [← mul_assoc, Nat.div_mul_cancel (hdvd _)]
    have hnat : M * n c u ≤ ∑ r, b c σ r * u r ∧
        (∑ r, b c σ r * u r = M * n c u ↔ emb c u ∈ σ.1) := by
      rw [hsum, hMn]
      exact ⟨Nat.mul_le_mul_left _ (ha ⟨c, σ⟩ u hu).1,
        (Nat.mul_right_inj hk.ne').trans (ha ⟨c, σ⟩ u hu).2⟩
    have hcast : L c σ (emb c u) = -((∑ r, b c σ r * u r : ℕ) : ℝ) := by
      rw [hLapply, Nat.cast_sum]
      simp only [Nat.cast_mul, emb]
    rw [hcast, ← Nat.cast_mul]
    exact ⟨neg_le_neg (Nat.cast_le.2 hnat.1), by rw [neg_inj, Nat.cast_inj]; exact hnat.2⟩
  have hne (c : K.Cell) : (Finset.univ : Finset (Δ.fan c).cones).Nonempty := by
    obtain ⟨τ, -⟩ := hsupp c 0 le_rfl
    exact ⟨τ, Finset.mem_univ _⟩
  let ψ (c : K.Cell) (v : K.rays c → ℝ) : ℝ := Finset.univ.sup' (hne c) fun σ => L c σ v
  have key (c : K.Cell) (τ : (Δ.fan c).cones) (T : Finset (K.rays c → ℕ)) (hTU : T ⊆ U c)
      (hTτ : ∀ u ∈ T, emb c u ∈ τ.1) (hT : gen c τ ⊆ T ∨ ∃ σ : (Δ.fan c).cones,
        ∀ l : (K.rays c → ℕ) → ℝ, (∀ u ∈ T, 0 ≤ l u) →
          L c σ (∑ u ∈ T, l u • emb c u) = ∑ u ∈ T, l u * -((M : ℝ) * n c u))
      (l : (K.rays c → ℕ) → ℝ) (hl : ∀ u ∈ T, 0 ≤ l u) :
      ψ c (∑ u ∈ T, l u • emb c u) = ∑ u ∈ T, l u * -((M : ℝ) * n c u) := by
    have h := exists_supportValue (Δ.fan c) (emb c) (U c) (n c) M (L c) (hL c) τ T hTU hTτ l hl
    have hatt : ∃ σ : (Δ.fan c).cones,
        L c σ (∑ u ∈ T, l u • emb c u) = ∑ u ∈ T, l u * -((M : ℝ) * n c u) := by
      rcases hT with hT | ⟨σ, hσ⟩
      · refine ⟨τ, (h.2 τ).2 ?_⟩
        exact Submodule.sum_mem (τ.1 : Submodule NNReal (K.rays c → ℝ)) fun u hu =>
          PointedCone.smul_mem τ.1 (hl u hu) (hTτ u hu)
      · exact ⟨σ, hσ l hl⟩
    obtain ⟨σ, hσ⟩ := hatt
    exact le_antisymm (Finset.sup'_le _ _ fun σ' _ => h.1 σ')
      (hσ ▸ Finset.le_sup' (fun σ => L c σ _) (Finset.mem_univ σ))
  -- every point of the orthant is a combination of generators of a cone containing it
  have hcomb (c : K.Cell) (τ : (Δ.fan c).cones) (v : K.rays c → ℝ) (hv : v ∈ τ.1) :
      ∃ l : (K.rays c → ℕ) → ℝ, (∀ u ∈ gen c τ, 0 ≤ l u) ∧ ∑ u ∈ gen c τ, l u • emb c u = v := by
    rw [hgen c τ] at hv
    obtain ⟨l, hl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hv
    exact ⟨fun u => (l u : ℝ), fun u _ => (l u).2, hl⟩
  refine (ConeComplex.Subdivision.isProjective_iff Δ).2 ⟨ψ, fun c d h hdc v hv hv0 => ?_,
    fun c σ hσ => ?_⟩
  · obtain ⟨τ, hτ⟩ := hsupp c v hv
    obtain ⟨l, hl, hlv⟩ := hcomb c τ v hτ
    let T := (gen c τ).filter fun u => l u ≠ 0
    have hTl : ∑ u ∈ T, l u • emb c u = v := by
      rw [← hlv]
      exact Finset.sum_filter_of_ne fun u _ hu h0 => hu (by rw [h0, zero_smul])
    have hTu0 : ∀ u ∈ T, ∀ r : K.rays c, r.1 ∉ K.rays d → u r = 0 := by
      intro u hu r hr
      obtain ⟨hug, hlu⟩ := Finset.mem_filter.1 hu
      have h0 : ∑ u ∈ gen c τ, l u * (u r : ℝ) = 0 := by
        have := congrFun hlv r
        rw [hv0 r hr, Finset.sum_apply] at this
        exact this
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        fun u hu => mul_nonneg (hl u hu) (Nat.cast_nonneg _)).1 h0 u hug
      exact_mod_cast (mul_eq_zero.1 h1).resolve_left hlu
    have hTU : T ⊆ U c := (Finset.filter_subset _ _).trans (hgenU c τ)
    have hTτ : ∀ u ∈ T, emb c u ∈ τ.1 :=
      fun u hu => hgenmem c τ u (Finset.mem_filter.1 hu).1
    have hTl0 : ∀ u ∈ T, 0 ≤ l u := fun u hu => hl u (Finset.mem_filter.1 hu).1
    have hcval : ψ c v = ∑ u ∈ T, l u * -((M : ℝ) * n c u) := by
      rw [← hTl]
      refine key c τ T hTU hTτ (Or.inr ⟨τ, fun l' hl' => ?_⟩) l hTl0
      have h' := exists_supportValue (Δ.fan c) (emb c) (U c) (n c) M (L c) (hL c) τ T hTU hTτ
        l' hl'
      exact (h'.2 τ).2 (Submodule.sum_mem (τ.1 : Submodule NNReal (K.rays c → ℝ)) fun u hu =>
        PointedCone.smul_mem τ.1 (hl' u hu) (hTτ u hu))
    -- the restricted vectors lie in one cone of the face
    let res : (K.rays c → ℝ) →ₗ[ℝ] (K.rays d → ℝ) := LinearMap.funLeft ℝ ℝ (Set.inclusion h)
    let w : K.rays c → ℝ := ∑ u ∈ T, emb c u
    have hwτ : w ∈ τ.1 := Submodule.sum_mem (τ.1 : Submodule NNReal (K.rays c → ℝ)) hTτ
    have hw0 : ∀ r : K.rays c, r.1 ∉ K.rays d → w r = 0 := by
      intro r hr
      change (∑ u ∈ T, emb c u) r = 0
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun u hu => by simp [emb, hTu0 u hu r hr]
    obtain ⟨τd, hτd⟩ := hsupp d (res w) (fun r => by
      change 0 ≤ (∑ u ∈ T, emb c u) (Set.inclusion h r)
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun u _ => Nat.cast_nonneg _)
    obtain ⟨σ₀, ⟨hσ₀, hσ₀0⟩, hσ₀d⟩ : τd.1 ∈ (fun σ => σ.map res) ''
        {σ | σ ∈ (Δ.fan c).cones ∧ ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0} := by
      rw [← Δ.face_compat c d h hdc]
      exact τd.2
    have hwσ₀ : w ∈ σ₀ := by
      rw [← hσ₀d] at hτd
      obtain ⟨x, hx, hxw⟩ := PointedCone.mem_map.1 hτd
      have : x = w := by
        funext r
        by_cases hr : r.1 ∈ K.rays d
        · exact congrFun hxw ⟨r.1, hr⟩
        · rw [hσ₀0 x hx r hr, hw0 r hr]
      exact this ▸ hx
    have hTσ₀ : ∀ u ∈ T, emb c u ∈ σ₀ := by
      intro u hu
      have hface' : (τ.1 ⊓ σ₀).IsFaceOf τ.1 := (Δ.fan c).inf_isFaceOf_left τ.2 hσ₀
      have hmem : ∑ v : T, emb c v.1 ∈ τ.1 ⊓ σ₀ := by
        rw [Finset.sum_coe_sort T (emb c)]
        exact ⟨hwτ, hwσ₀⟩
      exact (hface'.mem_of_sum_mem (f := fun v : T => emb c v.1) (fun v => hTτ v.1 v.2) hmem
        ⟨u, hu⟩).2
    have hTd : ∀ u ∈ T, emb d (u ∘ Set.inclusion h) ∈ τd.1 := by
      intro u hu
      rw [← hσ₀d]
      exact PointedCone.mem_map.2 ⟨emb c u, hTσ₀ u hu, rfl⟩
    -- the value on the face
    let q : (K.rays c → ℕ) → (K.rays d → ℕ) := fun u => u ∘ Set.inclusion h
    have hinj : Set.InjOn q T := by
      intro u hu u' hu' he
      funext r
      by_cases hr : r.1 ∈ K.rays d
      · exact congrFun he ⟨r.1, hr⟩
      · rw [hTu0 u hu r hr, hTu0 u' hu' r hr]
    have hinv : ∀ u ∈ T, ∃ u' ∈ T, q u' = q u := fun u hu => ⟨u, hu, rfl⟩
    let l' : (K.rays d → ℕ) → ℝ := fun v => ∑ u ∈ T.filter fun u => q u = v, l u
    have hl'q : ∀ u ∈ T, l' (q u) = l u := by
      intro u hu
      have : (T.filter fun u' => q u' = q u) = {u} := by
        ext u'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h' => hinj h'.1 hu h'.2, fun h' => ?_⟩
        subst h'
        exact ⟨hu, rfl⟩
      simp only [l', this, Finset.sum_singleton]
    have hsumd : ∑ v ∈ T.image q, l' v • emb d v = res v := by
      rw [Finset.sum_image hinj, ← hTl, map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hl'q u hu, map_smul]
      rfl
    have hvald : ∑ v ∈ T.image q, l' v * -((M : ℝ) * n d v) =
        ∑ u ∈ T, l u * -((M : ℝ) * n c u) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hl'q u hu, hface c d h hdc u (hTu0 u hu)]
    have hTdU : T.image q ⊆ U d := by
      intro v hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
      exact hUface c d h u (hTU hu) (hTu0 u hu)
    have hTdτ : ∀ v ∈ T.image q, emb d v ∈ τd.1 := by
      intro v hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
      exact hTd u hu
    have hdval : ψ d (res v) = ∑ v ∈ T.image q, l' v * -((M : ℝ) * n d v) := by
      rw [← hsumd]
      refine key d τd (T.image q) hTdU hTdτ (Or.inr ⟨τd, fun l'' hl'' => ?_⟩) l' fun v hv' => ?_
      · have h' := exists_supportValue (Δ.fan d) (emb d) (U d) (n d) M (L d) (hL d) τd
          (T.image q) hTdU hTdτ l'' hl''
        exact (h'.2 τd).2 (Submodule.sum_mem (τd.1 : Submodule NNReal (K.rays d → ℝ))
          fun v hv' => PointedCone.smul_mem τd.1 (hl'' v hv') (hTdτ v hv'))
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
        rw [hl'q u hu]
        exact hTl0 u hu
    exact hcval.trans (hvald.symm.trans hdval.symm)
  · refine ⟨L c ⟨σ, hσ⟩, fun m => ?_, fun v hv => ?_⟩
    · refine ⟨-∑ r, (b c ⟨σ, hσ⟩ r : ℤ) * m r, ?_⟩
      rw [hLapply]
      push_cast
      rfl
    · obtain ⟨τ, hτ⟩ := hsupp c v hv
      obtain ⟨l, hl, hlv⟩ := hcomb c τ v hτ
      have h := exists_supportValue (Δ.fan c) (emb c) (U c) (n c) M (L c) (hL c) τ (gen c τ)
        (hgenU c τ) (hgenmem c τ) l hl
      have hval : ψ c v = ∑ u ∈ gen c τ, l u * -((M : ℝ) * n c u) := by
        rw [← hlv]
        exact key c τ (gen c τ) (hgenU c τ) (hgenmem c τ) (Or.inl subset_rfl) l hl
      rw [hval, ← hlv]
      exact ⟨h.1 _, h.2 _⟩

end HodgeAtoms

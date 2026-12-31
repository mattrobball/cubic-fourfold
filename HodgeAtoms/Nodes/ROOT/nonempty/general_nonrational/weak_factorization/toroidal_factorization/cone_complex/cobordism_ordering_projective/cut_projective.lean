module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering.api

/-!
# Cuts at strictly increasing slopes are projective

If the circuits of a projective prism cobordism are listed with strictly increasing slopes of a
strictly convex support function, every ordering cut is a projective subdivision: its support
function is the fibrewise minimum of `ψ (v, t) - a t` for a slope `a` between consecutive
circuit slopes (the GIT chambers of AKMW 2.5).
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- A rational number strictly between the slopes before `k` and the slopes from `k` on. -/
private lemma exists_rat_between_slopes {m : ℕ} (s : Fin m → ℝ) (k : ℕ)
    (hk : ∀ i j : Fin m, i.val < k → k ≤ j.val → s i < s j) :
    ∃ a : ℚ, (∀ i : Fin m, i.val < k → s i < a) ∧ ∀ j : Fin m, k ≤ j.val → (a : ℝ) < s j := by
  classical
  set T := (Finset.univ.filter (fun i : Fin m => i.val < k)).image s with hT_def
  set U := (Finset.univ.filter (fun j : Fin m => k ≤ j.val)).image s with hU_def
  have hTU : ∀ x ∈ T, ∀ y ∈ U, x < y := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact hk i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  obtain ⟨lo, hlo1, hlo2⟩ : ∃ lo : ℝ, (∀ x ∈ T, x ≤ lo) ∧ ∀ y ∈ U, lo < y := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · rcases U.eq_empty_or_nonempty with hU | hU
      · exact ⟨0, by simp [hT], by simp [hU]⟩
      · refine ⟨U.min' hU - 1, by simp [hT], fun y hy => ?_⟩
        have := U.min'_le y hy
        linarith
    · exact ⟨T.max' hT, fun x hx => T.le_max' x hx,
        fun y hy => hTU _ (T.max'_mem hT) y hy⟩
  obtain ⟨up, hup1, hup2⟩ : ∃ up : ℝ, lo < up ∧ ∀ y ∈ U, up ≤ y := by
    rcases U.eq_empty_or_nonempty with hU | hU
    · exact ⟨lo + 1, by linarith, by simp [hU]⟩
    · exact ⟨U.min' hU, hlo2 _ (U.min'_mem hU), fun y hy => U.min'_le y hy⟩
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hup1
  refine ⟨a, fun i hi => ?_, fun j hj => ?_⟩
  · have hx : s i ∈ T := Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
    exact lt_of_le_of_lt (hlo1 _ hx) ha1
  · have hy : s j ∈ U := Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
    exact lt_of_lt_of_le ha2 (hup2 _ hy)

/-- Combine a supporting form `Mγ` of `F` (equality exactly on `γ`) with a partner form `T` of
opposite slope at `ι uΛ` into an integral form of slope `0` supporting `W • F` exactly on `γ`. -/
private lemma exists_cut_form {Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E] [Module ℝ E]
    (ι : Λ →+ E) (uΛ : Λ) (S γ : Set E) (F : E → ℝ) (Mγ : E →ₗ[ℝ] ℝ)
    (hMint : ∀ n, ∃ z : ℤ, Mγ (ι n) = z)
    (hMle : ∀ x ∈ S, Mγ x ≤ F x) (hMeq : ∀ x ∈ S, Mγ x = F x → x ∈ γ)
    (hMon : ∀ x ∈ γ, Mγ x = F x)
    (hneg : 0 < Mγ (ι uΛ) → ∃ (T : E →ₗ[ℝ] ℝ) (e : ℤ), 0 ≤ e ∧ (∀ n, ∃ z : ℤ, T (ι n) = z) ∧
      T (ι uΛ) < 0 ∧ (∀ x ∈ S, T x ≤ e * F x) ∧ ∀ x ∈ γ, T x = e * F x)
    (hpos : Mγ (ι uΛ) < 0 → ∃ (T : E →ₗ[ℝ] ℝ) (e : ℤ), 0 ≤ e ∧ (∀ n, ∃ z : ℤ, T (ι n) = z) ∧
      0 < T (ι uΛ) ∧ (∀ x ∈ S, T x ≤ e * F x) ∧ ∀ x ∈ γ, T x = e * F x) :
    ∃ (W : ℤ) (L : E →ₗ[ℝ] ℝ), 0 < W ∧ L (ι uΛ) = 0 ∧ (∀ n, ∃ z : ℤ, L (ι n) = z) ∧
      (∀ x ∈ S, L x ≤ W * F x) ∧ (∀ x ∈ S, L x = W * F x → x ∈ γ) ∧
      ∀ x ∈ γ, L x = W * F x := by
  have key : ∀ (α β : ℤ) (T : E →ₗ[ℝ] ℝ) (e : ℤ), 0 < α → 0 ≤ β → 0 ≤ e →
      (∀ n, ∃ z : ℤ, T (ι n) = z) → (α : ℝ) * Mγ (ι uΛ) + β * T (ι uΛ) = 0 →
      (∀ x ∈ S, T x ≤ e * F x) → (∀ x ∈ γ, T x = e * F x) →
      ∃ (W : ℤ) (L : E →ₗ[ℝ] ℝ), 0 < W ∧ L (ι uΛ) = 0 ∧ (∀ n, ∃ z : ℤ, L (ι n) = z) ∧
        (∀ x ∈ S, L x ≤ W * F x) ∧ (∀ x ∈ S, L x = W * F x → x ∈ γ) ∧
        ∀ x ∈ γ, L x = W * F x := by
    intro α β T e hα hβ he hTint hsum hTle hTon
    have hαR : (0 : ℝ) < α := by exact_mod_cast hα
    have hβR : (0 : ℝ) ≤ β := by exact_mod_cast hβ
    refine ⟨α + β * e, (α : ℝ) • Mγ + (β : ℝ) • T, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact hsum
    · intro n
      obtain ⟨z1, h1⟩ := hMint n
      obtain ⟨z2, h2⟩ := hTint n
      refine ⟨α * z1 + β * z2, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2]
      push_cast
      ring
    · intro x hx
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hMle x hx) hαR.le
      have h2 := mul_le_mul_of_nonneg_left (hTle x hx) hβR
      push_cast
      nlinarith
    · intro x hx heq
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at heq
      push_cast at heq
      have h1 := mul_le_mul_of_nonneg_left (hMle x hx) hαR.le
      have h2 := mul_le_mul_of_nonneg_left (hTle x hx) hβR
      have h3 : (α : ℝ) * Mγ x = α * F x := by nlinarith
      exact hMeq x hx (mul_left_cancel₀ hαR.ne' h3)
    · intro x hx
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMon x hx, hTon x hx]
      push_cast
      ring
  obtain ⟨z₀, hz₀⟩ := hMint uΛ
  rcases lt_trichotomy z₀ 0 with hz | hz | hz
  · have hlt : Mγ (ι uΛ) < 0 := by rw [hz₀]; exact_mod_cast hz
    obtain ⟨T, e, he, hTint, hTpos, hTle, hTon⟩ := hpos hlt
    obtain ⟨t₀, ht₀⟩ := hTint uΛ
    have ht₀pos : 0 < t₀ := by rw [ht₀] at hTpos; exact_mod_cast hTpos
    exact key t₀ (-z₀) T e ht₀pos (by omega) he hTint (by rw [hz₀, ht₀]; push_cast; ring)
      hTle hTon
  · refine key 1 0 0 0 one_pos le_rfl le_rfl (fun n => ⟨0, by simp⟩) ?_ (fun x _ => by simp)
      (fun x _ => by simp)
    rw [hz₀, hz]
    simp
  · have hlt : 0 < Mγ (ι uΛ) := by rw [hz₀]; exact_mod_cast hz
    obtain ⟨T, e, he, hTint, hTneg, hTle, hTon⟩ := hneg hlt
    obtain ⟨t₀, ht₀⟩ := hTint uΛ
    have ht₀neg : t₀ < 0 := by rw [ht₀] at hTneg; exact_mod_cast hTneg
    exact key (-t₀) z₀ T e (by omega) hz.le he hTint (by rw [hz₀, ht₀]; push_cast; ring)
      hTle hTon

/-- For a simplicial cobordism below height `0` and a face-compatible support function `ψ` with
strict integral supporting forms `M`: if the circuits are listed as `σ` with slopes `s` (every cone
containing a copy of `σ i` has slope `M (0, 1) = s i`), and the cut boundary cones of each stage
lie on the graph of face-compatible heights `g k`, each between the lower part (lower boundary of
`B`, where an integral form supports the lower height, or stars of earlier circuits) and the
remaining part (upper boundary at height `0`, or stars of later circuits), then the ordering cut
`Γ k` is projective whenever every slope before `k` is smaller than every slope from `k` on. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.cut_projective"]
theorem orderingCut_isProjective_of_slope
    (ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ)
    (M : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      γ ∈ (B.fan c).cones → ((K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ))
    (hψ : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v))
    (hM : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones),
      (∀ n : (K.rays c → ℤ) × ℤ, ∃ k : ℤ, M c γ hγ (K.heightLattice c n) = k) ∧
      ∀ v ∈ (B.fan c).support, M c γ hγ v ≤ ψ c v ∧ (M c γ hγ v = ψ c v ↔ v ∈ γ))
    (hb0 : ∀ c, ∀ p ∈ (B.fan c).support, p.2 ≤ 0)
    {m : ℕ} (σ : Fin m → OrderingCircuit B) (s : Fin m → ℝ)
    (hslope : ∀ (i : Fin m) (c : K.Cell) (τ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      IsOrderingCircuitCopy B (σ i) c τ → (hγ : γ ∈ (B.fan c).cones) → τ ≤ γ →
        M c γ hγ (0, 1) = s i)
    (Γ : Fin (m + 1) → K.Subdivision)
    (hcut : ∀ (k : Fin (m + 1)) c, ((Γ k).fan c).cones = OrderingCut B σ k c)
    (g : Fin (m + 1) → ∀ c : K.Cell, (K.rays c → ℝ) → ℝ)
    (hgraph : ∀ k c γ, γ ∈ OrderingCutBoundary B σ k c →
      γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g k c q.1)
    (hside : ∀ k c γ, γ ∈ OrderingCutBoundary B σ k c →
      (γ ∈ fanBoundaryCones (B.fan c) (0, -1) ∨
        ∃ j : Fin m, j.val < k.val ∧ γ ∈ OrderingStar B (σ j) c) ∧
      (γ ∈ fanBoundaryCones (B.fan c) (0, 1) ∨
        ∃ j : Fin m, k.val ≤ j.val ∧ γ ∈ OrderingStar B (σ j) c))
    (hgsupp : ∀ k c (v : K.rays c → ℝ), 0 ≤ v → (v, g k c v) ∈ (B.fan c).support)
    (hgface : ∀ (k : Fin (m + 1)) (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        g k d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = g k c v)
    (hbot : ∀ c, ∀ γ ∈ fanBoundaryCones (B.fan c) (0, -1),
      ∃ ℓ : (K.rays c → ℝ) →ₗ[ℝ] ℝ, (∀ n : K.rays c → ℤ, ∃ z : ℤ, ℓ (K.cellLattice c n) = z) ∧
        (∀ p ∈ (B.fan c).support, ℓ p.1 ≤ p.2) ∧ ∀ p ∈ γ, ℓ p.1 = p.2)
    (htop : ∀ c, ∀ γ ∈ fanBoundaryCones (B.fan c) (0, 1), ∀ p ∈ γ, p.2 = 0) :
    ∀ k : Fin (m + 1), (∀ i j : Fin m, i.val < k.val → k.val ≤ j.val → s i < s j) →
      (Γ k).IsProjective := by
  intro k hk
  classical
  obtain ⟨a, halo, hahi⟩ := exists_rat_between_slopes s k.val hk
  set P : ℤ := a.num with hP
  set Q : ℕ := a.den with hQ
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 a.den_pos
  have ha : (a : ℝ) = P / Q := by rw [Rat.cast_def]
  have hu : ∀ c, K.heightLattice c (0, 1) = ((0 : K.rays c → ℝ), (1 : ℝ)) := by
    intro c
    simp [ConeComplex.heightLattice]
  -- The tilted support function `Q ψ - P t` and its forms.
  have hMp_le : ∀ c γ (hγ : γ ∈ (B.fan c).cones), ∀ x ∈ (B.fan c).support,
      ((Q : ℝ) • M c γ hγ - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ) x ≤
        Q * ψ c x - P * x.2 := by
    intro c γ hγ x hx
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left ((hM c γ hγ).2 x hx).1 hQpos.le
    linarith
  have hMp_eq : ∀ c γ (hγ : γ ∈ (B.fan c).cones), ∀ x ∈ (B.fan c).support,
      ((Q : ℝ) • M c γ hγ - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ) x =
        Q * ψ c x - P * x.2 ↔ x ∈ γ := by
    intro c γ hγ x hx
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
    rw [← ((hM c γ hγ).2 x hx).2]
    constructor
    · intro h
      exact mul_left_cancel₀ hQpos.ne' (by linarith)
    · intro h
      rw [h]
  have hMp_int : ∀ c γ (hγ : γ ∈ (B.fan c).cones), ∀ n : (K.rays c → ℤ) × ℤ, ∃ z : ℤ,
      ((Q : ℝ) • M c γ hγ - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ)
        (K.heightLattice c n) = z := by
    intro c γ hγ n
    obtain ⟨z, hz⟩ := (hM c γ hγ).1 n
    refine ⟨Q * z - P * n.2, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, hz]
    simp [ConeComplex.heightLattice]
  have hcone_supp : ∀ c γ, γ ∈ (B.fan c).cones → ∀ x ∈ γ, x ∈ (B.fan c).support :=
    fun c γ hγ x hx => (B.fan c).subset_support hγ hx
  -- The slope of a star cone of `σ j` after tilting.
  have hstar_slope : ∀ c (j : Fin m) γ, γ ∈ OrderingStar B (σ j) c →
      ∃ (η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hη : η ∈ (B.fan c).cones), γ ≤ η ∧
        ((Q : ℝ) • M c η hη - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ)
          (K.heightLattice c (0, 1)) = Q * s j - P := by
    intro c j γ hγS
    obtain ⟨η, hη, ⟨τ, hτ, hτη⟩, hγη⟩ := mem_orderingStar.1 hγS
    refine ⟨η, hη, hγη.le, ?_⟩
    rw [hu c]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
    rw [hslope j c τ η hτ hη hτη.le, mul_one]
  have hsj_lt : ∀ j : Fin m, j.val < k.val → (Q : ℝ) * s j - P < 0 := by
    intro j hj
    have h1 := halo j hj
    rw [ha, lt_div_iff₀ hQpos] at h1
    linarith
  have hsj_gt : ∀ j : Fin m, k.val ≤ j.val → 0 < (Q : ℝ) * s j - P := by
    intro j hj
    have h1 := hahi j hj
    rw [ha, div_lt_iff₀ hQpos] at h1
    linarith
  -- A form for every cut cone.
  have hform : ∀ c, ∀ δ ∈ ((Γ k).fan c).cones, ∃ (W : ℤ)
      (L : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ), 0 < W ∧ L (0, 1) = 0 ∧
      (∀ n, ∃ z : ℤ, L (K.heightLattice c n) = z) ∧
      (∀ x ∈ (B.fan c).support, L x ≤ W * (Q * ψ c x - P * x.2)) ∧
      ∀ v : K.rays c → ℝ, 0 ≤ v →
        (L (v, g k c v) = W * (Q * ψ c (v, g k c v) - P * g k c v) ↔ v ∈ δ) := by
    intro c δ hδ
    rw [hcut k c, orderingCut_eq] at hδ
    obtain ⟨γ, hγcut, rfl⟩ := hδ
    obtain ⟨hγ, hγgraph⟩ := hgraph k c γ hγcut
    obtain ⟨hlowS, hupS⟩ := hside k c γ hγcut
    have hneg : 0 < ((Q : ℝ) • M c γ hγ - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ)
        (K.heightLattice c (0, 1)) → ∃ (T : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ) (e : ℤ), 0 ≤ e ∧
        (∀ n, ∃ z : ℤ, T (K.heightLattice c n) = z) ∧ T (K.heightLattice c (0, 1)) < 0 ∧
        (∀ x ∈ (B.fan c).support, T x ≤ e * (Q * ψ c x - P * x.2)) ∧
        ∀ x ∈ γ, T x = e * (Q * ψ c x - P * x.2) := by
      intro _
      -- a partner of negative slope: the lower boundary or an earlier star
      rcases hlowS with hbd | ⟨j, hj, hstar⟩
      · obtain ⟨ℓ, hℓint, hℓle, hℓon⟩ := hbot c γ hbd
        refine ⟨ℓ.comp (LinearMap.fst ℝ _ ℝ) - LinearMap.snd ℝ _ ℝ, 0, le_rfl, fun n => ?_,
          ?_, fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨z, hz⟩ := hℓint n.1
          refine ⟨z - n.2, ?_⟩
          simp [ConeComplex.heightLattice, hz]
        · rw [hu c]; simp
        · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, Int.cast_zero, zero_mul]
          linarith [hℓle x hx]
        · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, Int.cast_zero, zero_mul]
          linarith [hℓon x hx]
      · obtain ⟨η, hη, hγη, hslη⟩ := hstar_slope c j γ hstar
        refine ⟨(Q : ℝ) • M c η hη - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ, 1, zero_le_one,
          hMp_int c η hη, by rw [hslη]; exact hsj_lt j hj, fun x hx => ?_, fun x hx => ?_⟩
        · simp only [Int.cast_one, one_mul]; exact hMp_le c η hη x hx
        · simp only [Int.cast_one, one_mul]
          exact (hMp_eq c η hη x (hcone_supp c γ hγ x hx)).2 (hγη hx)
    have hpos : ((Q : ℝ) • M c γ hγ - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ)
        (K.heightLattice c (0, 1)) < 0 → ∃ (T : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ) (e : ℤ), 0 ≤ e ∧
        (∀ n, ∃ z : ℤ, T (K.heightLattice c n) = z) ∧ 0 < T (K.heightLattice c (0, 1)) ∧
        (∀ x ∈ (B.fan c).support, T x ≤ e * (Q * ψ c x - P * x.2)) ∧
        ∀ x ∈ γ, T x = e * (Q * ψ c x - P * x.2) := by
      intro _
      -- a partner of positive slope: the upper boundary or a later star
      rcases hupS with hbd | ⟨j, hj, hstar⟩
      · refine ⟨LinearMap.snd ℝ _ ℝ, 0, le_rfl,
          fun n => ⟨n.2, by simp [ConeComplex.heightLattice]⟩,
          by rw [hu c]; simp, fun x hx => ?_, fun x hx => ?_⟩
        · simp only [LinearMap.snd_apply, Int.cast_zero, zero_mul]; exact hb0 c x hx
        · simp only [LinearMap.snd_apply, Int.cast_zero, zero_mul]; exact htop c γ hbd x hx
      · obtain ⟨η, hη, hγη, hslη⟩ := hstar_slope c j γ hstar
        refine ⟨(Q : ℝ) • M c η hη - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ, 1, zero_le_one,
          hMp_int c η hη, by rw [hslη]; exact hsj_gt j hj, fun x hx => ?_, fun x hx => ?_⟩
        · simp only [Int.cast_one, one_mul]; exact hMp_le c η hη x hx
        · simp only [Int.cast_one, one_mul]
          exact (hMp_eq c η hη x (hcone_supp c γ hγ x hx)).2 (hγη hx)
    obtain ⟨W, L, hW, hL0, hLint, hLle, hLeq, hLon⟩ :=
      exists_cut_form (K.heightLattice c) (0, 1) (B.fan c).support γ
        (fun x => Q * ψ c x - P * x.2)
        ((Q : ℝ) • M c γ hγ - (P : ℝ) • LinearMap.snd ℝ (K.rays c → ℝ) ℝ)
        (hMp_int c γ hγ) (hMp_le c γ hγ) (fun x hx h => (hMp_eq c γ hγ x hx).1 h)
        (fun x hx => (hMp_eq c γ hγ x (hcone_supp c γ hγ x hx)).2 hx) hneg hpos
    refine ⟨W, L, hW, by rw [← hu c]; exact hL0, hLint, hLle, fun v hv => ⟨fun h => ?_, ?_⟩⟩
    · exact ⟨_, hLeq _ (hgsupp k c v hv) h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx2 : x = (x.1, g k c x.1) := Prod.ext rfl (hγgraph x hx)
      have hon := hLon x hx
      rw [hγgraph x hx] at hon
      change L (x.1, g k c x.1) = W * (Q * ψ c (x.1, g k c x.1) - P * g k c x.1)
      rw [← hx2]
      exact hon
  choose W L hW hL0 hLint hLle hLiff using hform
  -- A common multiple of all the weights.
  haveI : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  letI : Fintype K.Cell := Fintype.ofFinite _
  have hfin : ∀ c, ((Γ k).fan c).cones.Finite := fun c => ((Γ k).fan c).finite_cones
  let W' : ∀ c, PointedCone ℝ (K.rays c → ℝ) → ℤ := fun c δ =>
    if h : δ ∈ ((Γ k).fan c).cones then W c δ h else 1
  have hW'pos : ∀ c δ, 0 < W' c δ := by
    intro c δ
    simp only [W']
    split
    · exact hW _ _ _
    · exact one_pos
  let N : ℤ := ∏ c, ∏ δ ∈ (hfin c).toFinset, W' c δ
  have hNpos : 0 < N := Finset.prod_pos fun c _ => Finset.prod_pos fun δ _ => hW'pos c δ
  have hdiv : ∀ c δ (h : δ ∈ ((Γ k).fan c).cones), W c δ h ∣ N := by
    intro c δ h
    have h1 : W' c δ ∣ ∏ δ ∈ (hfin c).toFinset, W' c δ :=
      Finset.dvd_prod_of_mem _ ((hfin c).mem_toFinset.2 h)
    have h2 : (∏ δ ∈ (hfin c).toFinset, W' c δ) ∣ N :=
      Finset.dvd_prod_of_mem (fun c => ∏ δ ∈ (hfin c).toFinset, W' c δ) (Finset.mem_univ c)
    have h3 : W' c δ = W c δ h := dif_pos h
    rw [h3] at h1
    exact h1.trans h2
  rw [ConeComplex.Subdivision.isProjective_iff]
  refine ⟨fun c v => (N : ℝ) * (Q * ψ c (v, g k c v) - P * g k c v), ?_, ?_⟩
  · intro c d h hface v hv hvan
    have hg := hgface k c d h hface v hv hvan
    have hψ' := hψ c d h hface (v, g k c v) (hgsupp k c v hv) hvan
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply] at hψ'
    dsimp only
    rw [hg, hψ']
  · intro c δ hδ
    obtain ⟨R, hR⟩ := hdiv c δ hδ
    have hRpos : 0 < R := by
      have := hW c δ hδ
      rw [hR] at hNpos
      exact pos_of_mul_pos_right hNpos this.le
    have hRR : (0 : ℝ) < R := by exact_mod_cast hRpos
    have hNR : (N : ℝ) = W c δ hδ * R := by rw [hR]; push_cast; ring
    refine ⟨(R : ℝ) • (L c δ hδ).comp (LinearMap.inl ℝ (K.rays c → ℝ) ℝ), fun n => ?_,
      fun v hv => ?_⟩
    · obtain ⟨z, hz⟩ := hLint c δ hδ (n, 0)
      refine ⟨R * z, ?_⟩
      have hn : K.heightLattice c (n, 0) = (K.cellLattice c n, 0) := by
        simp [ConeComplex.heightLattice]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
      rw [← hn, hz]
      push_cast
      ring
    · have hsplit : L c δ hδ (v, 0) = L c δ hδ (v, g k c v) := by
        have he : (v, g k c v) = (v, (0 : ℝ)) + g k c v • ((0 : K.rays c → ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [he, map_add, map_smul, hL0 c δ hδ, smul_zero, add_zero]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
      rw [hsplit, hNR]
      have hle := hLle c δ hδ (v, g k c v) (hgsupp k c v hv)
      simp only at hle
      refine ⟨by nlinarith, ⟨fun heq => ?_, fun hvδ => ?_⟩⟩
      · have heq' : L c δ hδ (v, g k c v) =
            W c δ hδ * (Q * ψ c (v, g k c v) - P * g k c v) := by
          have : (R : ℝ) * L c δ hδ (v, g k c v) =
              R * (W c δ hδ * (Q * ψ c (v, g k c v) - P * g k c v)) := by linarith
          exact mul_left_cancel₀ hRR.ne' this
        exact (hLiff c δ hδ v hv).1 heq'
      · rw [(hLiff c δ hδ v hv).2 hvδ]
        ring

end ConeComplex.Cobordism

end HodgeAtoms

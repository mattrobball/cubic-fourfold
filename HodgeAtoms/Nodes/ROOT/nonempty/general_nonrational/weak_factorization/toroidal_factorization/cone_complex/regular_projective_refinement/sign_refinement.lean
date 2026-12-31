module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.star_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.exists_smooth_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.face_rays
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.ray_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Refining until integral linear forms have constant sign (De Concini–Procesi)

Let `L` be an integral linear form on the cells of a cone complex, compatible with the faces. A
regular projective subdivision has a regular projective refinement on each cone of which `L` has
constant sign. As long as `L` changes sign on a cone, some two-dimensional cone `ℝ≥0 a + ℝ≥0 b`
has `L a > 0 > L b`; star subdividing along such a cone with `L a - L b` as large as possible
removes this pair, and every new pair has a smaller difference.
-/

public section

namespace HodgeAtoms

open TauCeti TauCeti.Toric

universe u

section Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
  {L : N →+ ℤ} {a b a₀ b₀ : N}

/-- Two rays of a fan, spanned by primitive vectors `a` and `b`, which span a cone of the fan and
on which the integral form `L` is positive and negative respectively. -/
private structure SignPair (Φ : Fan i) (L : N →+ ℤ) (a b : N) : Prop where
  left_primitive : IsPrimitive a
  right_primitive : IsPrimitive b
  left_mem : PointedCone.hull ℝ {i a} ∈ Φ.cones
  right_mem : PointedCone.hull ℝ {i b} ∈ Φ.cones
  pair_mem : PointedCone.hull ℝ {i a, i b} ∈ Φ.cones
  pos : 0 < L a
  neg : L b < 0

/-- A fan has only finitely many pairs of rays with opposite signs. -/
private theorem SignPair.finite (Φ : Fan i) (L : N →+ ℤ) :
    {p : N × N | SignPair Φ L p.1 p.2}.Finite := by
  refine Set.Finite.of_injOn (f := fun p => (PointedCone.hull ℝ {i p.1}, PointedCone.hull ℝ {i p.2}))
    (t := Φ.cones ×ˢ Φ.cones) (fun p hp => ⟨hp.left_mem, hp.right_mem⟩) ?_
    (Φ.finite_cones.prod Φ.finite_cones)
  intro p hp q hq hpq
  exact Prod.ext
    (eq_of_hull_singleton_eq Φ.lattice hp.left_primitive hq.left_primitive (congrArg Prod.fst hpq))
    (eq_of_hull_singleton_eq Φ.lattice hp.right_primitive hq.right_primitive
      (congrArg Prod.snd hpq))

/-- A vector on which `L` is positive is no multiple of one on which it is negative. -/
private theorem SignPair.ne_nsmul_right (h : SignPair Φ L a b) (n : ℕ) : a ≠ n • b := by
  intro hab
  have h1 := h.pos
  have h2 := h.neg
  rw [hab, map_nsmul, nsmul_eq_mul] at h1
  nlinarith [Int.natCast_nonneg n]

/-- A vector on which `L` is negative is no multiple of one on which it is positive. -/
private theorem SignPair.ne_nsmul_left (h : SignPair Φ L a b) (n : ℕ) : b ≠ n • a := by
  intro hab
  have h1 := h.pos
  have h2 := h.neg
  rw [hab, map_nsmul, nsmul_eq_mul] at h2
  nlinarith [Int.natCast_nonneg n]

/-- The cone of a pair of rays with opposite signs is not zero. -/
private theorem SignPair.ne_bot (h : SignPair Φ L a b) : PointedCone.hull ℝ {i a, i b} ≠ ⊥ := by
  intro h0
  have h1 : i a ∈ PointedCone.hull ℝ {i a, i b} := PointedCone.subset_hull (Or.inl rfl)
  rw [h0, Submodule.mem_bot] at h1
  exact h.left_primitive.ne_zero (Φ.lattice.injective (h1.trans (map_zero i).symm))

/-- After a star subdivision along a pair of rays with opposite signs of largest difference, that
pair is gone, and every other pair with opposite signs is an old one or has a smaller
difference. -/
private theorem SignPair.star (hΦ : Φ.IsRegular) (h₀ : SignPair Φ L a₀ b₀)
    (hmax : ∀ a b, SignPair Φ L a b → L a - L b ≤ L a₀ - L b₀)
    (h : SignPair (Φ.starSubdivisionAlong hΦ h₀.pair_mem) L a b) :
    L a - L b < L a₀ - L b₀ ∨ (SignPair Φ L a b ∧ ¬ (a = a₀ ∧ b = b₀)) := by
  have hw := add_eq_sum_primitiveGenerator h₀.pair_mem h₀.left_primitive h₀.right_primitive
    h₀.ne_nsmul_right h₀.ne_nsmul_left
  have hiff := fun C => mem_starSubdivisionAlong_iff hΦ h₀.pair_mem hw (C := C)
  obtain ⟨-, -, hwτ⟩ := sum_primitiveGenerator_mem h₀.pair_mem hw
  have hw0 : a₀ + b₀ ≠ 0 := by
    intro h0
    have h1 := hwτ ⊥ (Φ.bot_mem h₀.pair_mem) (by rw [h0, map_zero]; exact Submodule.zero_mem _)
    exact h₀.ne_bot (le_bot_iff.1 h1)
  have hLw : L (a₀ + b₀) = L a₀ + L b₀ := map_add _ _ _
  have hray : ∀ x, IsPrimitive x →
      PointedCone.hull ℝ {i x} ∈ (Φ.starSubdivisionAlong hΦ h₀.pair_mem).cones →
      PointedCone.hull ℝ {i x} ∈ Φ.cones ∨ ∃ n : ℕ, 1 ≤ n ∧ a₀ + b₀ = n • x := by
    intro x hx hxm
    rcases (hiff _).1 hxm with h1 | ⟨τ, -, -, γ, -, -, hC⟩
    · exact Or.inl h1.1
    · exact Or.inr (exists_nsmul_eq_of_mem_hull Φ.lattice hx hw0
        (hC ▸ Submodule.mem_sup_right (PointedCone.subset_hull rfl)))
  obtain ⟨τ, hτ, hle⟩ := Φ.exists_cone_le_of_mem_starSubdivisionAlong_cones hΦ h₀.pair_mem
    h.pair_mem
  have haτ : i a ∈ τ := hle (PointedCone.subset_hull (Or.inl rfl))
  have hbτ : i b ∈ τ := hle (PointedCone.subset_hull (Or.inr rfl))
  have hstar : ∀ x (n : ℕ), a₀ + b₀ = n • x → i x ∈ τ → i a₀ ∈ τ ∧ i b₀ ∈ τ := by
    intro x n hn hxτ
    have h1 := hwτ τ hτ (by rw [hn, map_nsmul]; exact nsmul_mem hxτ n)
    exact ⟨h1 (PointedCone.subset_hull (Or.inl rfl)), h1 (PointedCone.subset_hull (Or.inr rfl))⟩
  have h1 := h.pos
  have h2 := h.neg
  have h3 := h₀.pos
  have h4 := h₀.neg
  rcases hray a h.left_primitive h.left_mem with ha | ⟨n, hn1, hn⟩ <;>
    rcases hray b h.right_primitive h.right_mem with hb | ⟨m, hm1, hm⟩
  · refine Or.inr ⟨⟨h.left_primitive, h.right_primitive, ha, hb,
      hull_pair_mem hΦ hτ h.left_primitive h.right_primitive ha hb haτ hbτ, h1, h2⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    rcases (hiff _).1 h.pair_mem with h5 | ⟨τ', hτ', hστ', γ, hγ, hσγ, hC⟩
    · exact h5.2 le_rfl
    · have haτ' : i a ∈ τ' := hστ' (PointedCone.subset_hull (Or.inl rfl))
      have hbτ' : i b ∈ τ' := hστ' (PointedCone.subset_hull (Or.inr rfl))
      have h6 : i a ∈ γ := by
        refine mem_of_mem_sup_hull_add (y := i b)
          (Φ.isFaceOf_of_le hτ' ha ((Submodule.span_singleton_le_iff_mem _ _).2 haτ')) hγ.le hbτ'
          (fun h7 => ?_) ?_
        · obtain ⟨k, -, hk⟩ := exists_nsmul_eq_of_mem_hull Φ.lattice h.left_primitive
            h.right_primitive.ne_zero h7
          exact h.ne_nsmul_left k hk
        · rw [← map_add, ← hC]
          exact PointedCone.subset_hull (Or.inl rfl)
      have h8 : i b ∈ γ := by
        refine mem_of_mem_sup_hull_add (y := i a)
          (Φ.isFaceOf_of_le hτ' hb ((Submodule.span_singleton_le_iff_mem _ _).2 hbτ')) hγ.le haτ'
          (fun h7 => ?_) ?_
        · obtain ⟨k, -, hk⟩ := exists_nsmul_eq_of_mem_hull Φ.lattice h.right_primitive
            h.left_primitive.ne_zero h7
          exact h.ne_nsmul_right k hk
        · rw [add_comm, ← map_add, ← hC]
          exact PointedCone.subset_hull (Or.inr rfl)
      refine hσγ (Submodule.span_le.2 ?_)
      rintro _ (rfl | rfl)
      · exact h6
      · exact h8
  · left
    obtain ⟨ha₀τ, hb₀τ⟩ := hstar b m hm hbτ
    have h5 := hmax a b₀ ⟨h.left_primitive, h₀.right_primitive, ha, h₀.right_mem,
      hull_pair_mem hΦ hτ h.left_primitive h₀.right_primitive ha h₀.right_mem haτ hb₀τ, h1, h4⟩
    rw [hm, map_nsmul, nsmul_eq_mul] at hLw
    have h6 : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    nlinarith
  · left
    obtain ⟨ha₀τ, hb₀τ⟩ := hstar a n hn haτ
    have h5 := hmax a₀ b ⟨h₀.left_primitive, h.right_primitive, h₀.left_mem, hb,
      hull_pair_mem hΦ hτ h₀.left_primitive h.right_primitive h₀.left_mem hb ha₀τ hbτ, h3, h2⟩
    rw [hn, map_nsmul, nsmul_eq_mul] at hLw
    have h6 : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    nlinarith
  · exfalso
    have h5 : (n : ℤ) * L a = m * L b := by
      have h6 := congrArg L (hn.symm.trans hm)
      rwa [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h6
    have h6 : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    have h7 : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    nlinarith

/-- A form without pairs of rays of opposite signs has constant sign on every cone. -/
private theorem forall_nonneg_or_forall_nonpos (hΦ : Φ.IsRegular)
    (hno : ∀ a b, ¬ SignPair Φ L a b) {C : PointedCone ℝ V} (hC : C ∈ Φ.cones) :
    (∀ v ∈ C, 0 ≤ Φ.lattice.realCharacter L v) ∨ ∀ v ∈ C, Φ.lattice.realCharacter L v ≤ 0 := by
  have hT := Φ.isToricCone hC
  have hgen : ∀ (φ : V →ₗ[ℝ] ℝ),
      (∀ ρ, 0 ≤ φ (i (primitiveGenerator Φ.lattice hT ρ))) → ∀ v ∈ C, 0 ≤ φ v := by
    intro φ hφ v hv
    rw [← hT.hull_primitiveGenerator Φ.lattice] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨ρ, rfl⟩, rfl⟩ := hx
      exact hφ ρ
    | zero => rw [map_zero]
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_nonneg hx hy
    | smul t x _ hx =>
      have h1 : φ (t • x) = (t : ℝ) * φ x := map_smul φ (t : ℝ) x
      rw [h1]
      exact mul_nonneg t.2 hx
  by_cases hpos : ∃ ρ, 0 < L (primitiveGenerator Φ.lattice hT ρ)
  · obtain ⟨ρ, hρ⟩ := hpos
    refine Or.inl (hgen _ fun ρ' => ?_)
    rw [Φ.lattice.realCharacter_apply]
    by_contra! hneg
    have hρm := hull_primitiveGenerator_mem hC ρ
    have hρm' := hull_primitiveGenerator_mem hC ρ'
    have h1 := primitiveGenerator_isPrimitive Φ.lattice hT ρ
    have h2 := primitiveGenerator_isPrimitive Φ.lattice hT ρ'
    exact hno _ _ ⟨h1, h2, hρm, hρm', hull_pair_mem hΦ hC h1 h2 hρm hρm'
      (ρ.val.isFaceOf.le (primitiveGenerator_mem _ _ ρ))
      (ρ'.val.isFaceOf.le (primitiveGenerator_mem _ _ ρ')), hρ, by exact_mod_cast hneg⟩
  · push Not at hpos
    refine Or.inr fun v hv => ?_
    have h1 := hgen (-Φ.lattice.realCharacter L) (fun ρ => by
      rw [LinearMap.neg_apply, Φ.lattice.realCharacter_apply]
      exact neg_nonneg.2 (by exact_mod_cast hpos ρ)) v hv
    rw [LinearMap.neg_apply] at h1
    exact neg_nonneg.1 h1

end Fan

section Complex

variable {K : ConeComplex.{u}} {Δ : K.Subdivision}

/-- A pair of rays with opposite signs in the fan of a face is the same as one in the larger fan,
extended by zero. -/
private theorem signPair_faceExtend_iff {L : ∀ c : K.Cell, (K.rays c → ℤ) →+ ℤ}
    (hL : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c → ∀ a,
      L c (ConeComplex.faceExtendInt h a) = L d a)
    {d c : K.Cell} (h : K.rays d ⊆ K.rays c) (hdc : K.faceLE d c) (a b : K.rays d → ℤ) :
    SignPair (Δ.fan c) (L c) (ConeComplex.faceExtendInt h a) (ConeComplex.faceExtendInt h b) ↔
      SignPair (Δ.fan d) (L d) a b := by
  have hprim := isPrimitive_faceExtendInt_iff h
  have h1 := hull_faceExtendInt_mem_iff (Δ := Δ) h hdc
  have h2 : PointedCone.hull ℝ {K.cellLattice c (ConeComplex.faceExtendInt h a),
      K.cellLattice c (ConeComplex.faceExtendInt h b)} ∈ (Δ.fan c).cones ↔
        PointedCone.hull ℝ {K.cellLattice d a, K.cellLattice d b} ∈ (Δ.fan d).cones := by
    rw [← Δ.map_faceExtend_mem_iff h hdc, map_faceExtend_hull, Set.image_pair,
      cellLattice_faceExtendInt, cellLattice_faceExtendInt]
  constructor
  · rintro ⟨p1, p2, p3, p4, p5, p6, p7⟩
    exact ⟨(hprim a).1 p1, (hprim b).1 p2, (h1 a).1 p3, (h1 b).1 p4, h2.1 p5,
      (hL c d h hdc a) ▸ p6, (hL c d h hdc b) ▸ p7⟩
  · rintro ⟨p1, p2, p3, p4, p5, p6, p7⟩
    exact ⟨(hprim a).2 p1, (hprim b).2 p2, (h1 a).2 p3, (h1 b).2 p4, h2.2 p5,
      (hL c d h hdc a).symm ▸ p6, (hL c d h hdc b).symm ▸ p7⟩

/-- One star subdivision along a pair of rays of opposite signs with the largest difference in all
the cells. -/
private theorem exists_star_step {L : ∀ c : K.Cell, (K.rays c → ℤ) →+ ℤ}
    (hL : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c → ∀ a,
      L c (ConeComplex.faceExtendInt h a) = L d a)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) {c : K.Cell} {a₀ b₀ : K.rays c → ℤ}
    (h₀ : SignPair (Δ.fan c) (L c) a₀ b₀)
    (hmax : ∀ c' a b, SignPair (Δ.fan c') (L c') a b → L c' a - L c' b ≤ L c a₀ - L c b₀) :
    ∃ Δ' : K.Subdivision, (∀ c', (Δ'.fan c').IsRegular) ∧ (Δ.IsProjective → Δ'.IsProjective) ∧
      (∀ c', (Δ'.fan c').IsSubdivision (Δ.fan c')) ∧
      (∀ c' a b, SignPair (Δ'.fan c') (L c') a b →
        L c' a - L c' b < L c a₀ - L c b₀ ∨ SignPair (Δ.fan c') (L c') a b) ∧
      ¬ SignPair (Δ'.fan c) (L c) a₀ b₀ := by
  classical
  obtain ⟨-, -, -, -, -, hmono, hex, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have ha₀ := nonneg_of_hull_mem h₀.left_mem
  have hb₀ := nonneg_of_hull_mem h₀.right_mem
  -- the smallest cell containing both vectors
  obtain ⟨c₀, ⟨hc₀, hS⟩, -⟩ := hex c {r | ∃ h : r ∈ K.rays c, 0 < a₀ ⟨r, h⟩ + b₀ ⟨r, h⟩}
    fun r hr => hr.1
  have h := hmono _ _ hc₀
  have hout : ∀ r : K.rays c, r.1 ∉ K.rays c₀ → a₀ r = 0 ∧ b₀ r = 0 := by
    intro r hr
    have h1 : ¬ 0 < a₀ r + b₀ r := fun h2 => hr (hS ▸ ⟨r.2, h2⟩)
    have h2 := ha₀ r
    have h3 := hb₀ r
    omega
  have hext : ∀ x : K.rays c → ℤ, (∀ r : K.rays c, r.1 ∉ K.rays c₀ → x r = 0) →
      ConeComplex.faceExtendInt h (fun r => x (Set.inclusion h r)) = x := by
    intro x hx
    funext r
    rw [ConeComplex.faceExtendInt_apply]
    by_cases hr : r.1 ∈ K.rays c₀
    · exact dite_eq_left hr
    · rw [dite_eq_right hr, hx r hr]
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, ConeComplex.faceExtendInt h a₁ = a₀ :=
    ⟨_, hext a₀ fun r hr => (hout r hr).1⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, ConeComplex.faceExtendInt h b₁ = b₀ :=
    ⟨_, hext b₀ fun r hr => (hout r hr).2⟩
  have h₁ : SignPair (Δ.fan c₀) (L c₀) a₁ b₁ := by
    rw [← signPair_faceExtend_iff hL h hc₀, ha₁, hb₁]
    exact h₀
  have hLa : L c₀ a₁ = L c a₀ := by rw [← ha₁, hL c c₀ h hc₀]
  have hLb : L c₀ b₁ = L c b₀ := by rw [← hb₁, hL c c₀ h hc₀]
  have hpos : ∃ v ∈ PointedCone.hull ℝ {K.cellLattice c₀ a₁, K.cellLattice c₀ b₁}, ∀ r, 0 < v r := by
    refine ⟨K.cellLattice c₀ a₁ + K.cellLattice c₀ b₁,
      Submodule.add_mem _ (PointedCone.subset_hull (Or.inl rfl))
        (PointedCone.subset_hull (Or.inr rfl)), fun r => ?_⟩
    have h1 : r.1 ∈ {r | ∃ h : r ∈ K.rays c, 0 < a₀ ⟨r, h⟩ + b₀ ⟨r, h⟩} := hS ▸ r.2
    obtain ⟨hr, h2⟩ := h1
    have h3 : ∀ (x₁ : K.rays c₀ → ℤ) (x : K.rays c → ℤ), ConeComplex.faceExtendInt h x₁ = x →
        x ⟨r.1, hr⟩ = x₁ r := by
      rintro x₁ _ rfl
      rw [ConeComplex.faceExtendInt_apply]
      exact dite_eq_left r.2
    rw [h3 a₁ a₀ ha₁, h3 b₁ b₀ hb₁] at h2
    change (0 : ℝ) < (a₁ r : ℝ) + (b₁ r : ℝ)
    exact_mod_cast h2
  obtain ⟨Δ', hreg, hat⟩ := ConeComplex.Subdivision.exists_isSmoothStarSubdivisionAt hΔ c₀ _
    h₁.pair_mem h₁.ne_bot hpos
  have hat' := (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΔ c₀ _ h₁.pair_mem h₁.ne_bot
    hpos).1 hat
  have hfan : ∀ c' (hc' : K.faceLE c₀ c')
      (h₂ : SignPair (Δ.fan c') (L c') (ConeComplex.faceExtendInt (hmono _ _ hc') a₁)
        (ConeComplex.faceExtendInt (hmono _ _ hc') b₁)),
      Δ'.fan c' = (Δ.fan c').starSubdivisionAlong (hΔ c') h₂.pair_mem := by
    intro c' hc' h₂
    have h3 : PointedCone.hull ℝ {K.cellLattice c' (ConeComplex.faceExtendInt (hmono _ _ hc') a₁),
        K.cellLattice c' (ConeComplex.faceExtendInt (hmono _ _ hc') b₁)} =
        (PointedCone.hull ℝ {K.cellLattice c₀ a₁, K.cellLattice c₀ b₁}).map
          (ConeComplex.faceExtend (hmono _ _ hc')) := by
      rw [map_faceExtend_hull, Set.image_pair, cellLattice_faceExtendInt, cellLattice_faceExtendInt]
    refine (hat' c').1 (hmono _ _ hc') hc' _ h₂.pair_mem ?_ ?_
    · rw [h3]
      rintro _ ⟨v, -, rfl⟩ r hr
      exact ConeComplex.faceExtend_apply_eq_zero _ v hr
    · rw [h3]
      ext x
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have h1 := ConeComplex.funLeft_faceExtend (hmono _ _ hc') v
        exact h1.symm ▸ hv
      · intro hx
        exact ⟨_, ⟨x, hx, rfl⟩, ConeComplex.funLeft_faceExtend _ x⟩
  have hfan' : ∀ c', ¬ K.faceLE c₀ c' → Δ'.fan c' = Δ.fan c' := fun c' hc' =>
    (hat' c').2 fun ⟨_, h1, _⟩ => hc' h1
  have hstep : ∀ c' (hc' : K.faceLE c₀ c') a b, SignPair (Δ'.fan c') (L c') a b →
      L c' a - L c' b < L c a₀ - L c b₀ ∨ (SignPair (Δ.fan c') (L c') a b ∧
        ¬ (a = ConeComplex.faceExtendInt (hmono _ _ hc') a₁ ∧
          b = ConeComplex.faceExtendInt (hmono _ _ hc') b₁)) := by
    intro c' hc' a b hab
    have h₂ := (signPair_faceExtend_iff hL (hmono _ _ hc') hc' a₁ b₁).2 h₁
    rw [hfan c' hc' h₂] at hab
    have h3 := SignPair.star (hΔ c') h₂ (fun a b hab => by
      rw [hL _ _ _ hc', hL _ _ _ hc', hLa, hLb]
      exact hmax c' a b hab) hab
    rwa [hL _ _ _ hc', hL _ _ _ hc', hLa, hLb] at h3
  refine ⟨Δ', hreg, fun hproj => ?_, fun c' => ?_, fun c' a b hab => ?_, fun hab => ?_⟩
  · exact ConeComplex.Subdivision.IsProjective.of_isSmoothStarSubdivision hΔ hproj
      ((ConeComplex.Subdivision.isSmoothStarSubdivision_iff hΔ).2 ⟨c₀, _, _, _, _, hat⟩)
  · by_cases hc' : K.faceLE c₀ c'
    · have h₂ := (signPair_faceExtend_iff hL (hmono _ _ hc') hc' a₁ b₁).2 h₁
      rw [hfan c' hc' h₂]
      exact Fan.starSubdivisionAlong_isSubdivision _ _ _ h₂.ne_bot
    · rw [hfan' c' hc']
      exact Fan.IsSubdivision.refl _
  · by_cases hc' : K.faceLE c₀ c'
    · exact (hstep c' hc' a b hab).imp_right And.left
    · rw [hfan' c' hc'] at hab
      exact Or.inr hab
  · rcases hstep c hc₀ a₀ b₀ hab with h1 | h1
    · exact lt_irrefl _ h1
    · exact h1.2 ⟨ha₁.symm, hb₁.symm⟩

/-- Finitely many star subdivisions remove all pairs of rays of opposite signs. -/
private theorem exists_no_signPair {L : ∀ c : K.Cell, (K.rays c → ℤ) →+ ℤ}
    (hL : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c → ∀ a,
      L c (ConeComplex.faceExtendInt h a) = L d a) (P : ℕ) :
    ∀ Δ : K.Subdivision, (∀ c, (Δ.fan c).IsRegular) → Δ.IsProjective →
      (∀ c a b, SignPair (Δ.fan c) (L c) a b → L c a - L c b ≤ P) →
      ∃ Δ' : K.Subdivision, (∀ c, (Δ'.fan c).IsRegular) ∧ Δ'.IsProjective ∧
        (∀ c, (Δ'.fan c).IsSubdivision (Δ.fan c)) ∧
        ∀ c a b, ¬ SignPair (Δ'.fan c) (L c) a b := by
  classical
  have hcell : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  induction P with
  | zero =>
    intro Δ hΔ hproj hP
    refine ⟨Δ, hΔ, hproj, fun c => Fan.IsSubdivision.refl _, fun c a b hab => ?_⟩
    have h1 := hP c a b hab
    have h2 := hab.pos
    have h3 := hab.neg
    push_cast at h1
    omega
  | succ P ih =>
    intro Δ hΔ hproj hP
    let S : K.Subdivision → Set (Σ c : K.Cell, (K.rays c → ℤ) × (K.rays c → ℤ)) := fun Δ =>
      {p | SignPair (Δ.fan p.1) (L p.1) p.2.1 p.2.2 ∧ L p.1 p.2.1 - L p.1 p.2.2 = P + 1}
    have hfin : ∀ Δ, (S Δ).Finite := by
      intro Δ
      have h1 : (⋃ c : K.Cell, Sigma.mk c ''
          {p : (K.rays c → ℤ) × (K.rays c → ℤ) | SignPair (Δ.fan c) (L c) p.1 p.2}).Finite :=
        Set.finite_iUnion fun c => (SignPair.finite (Δ.fan c) (L c)).image _
      refine h1.subset ?_
      rintro ⟨c, p⟩ hp
      exact Set.mem_iUnion.2 ⟨c, p, hp.1, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, (S Δ).ncard = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing Δ with
    | _ n ihn =>
      by_cases hne : (S Δ).Nonempty
      · obtain ⟨⟨c, a₀, b₀⟩, h₀, heq⟩ := hne
        change L c a₀ - L c b₀ = P + 1 at heq
        obtain ⟨Δ₁, hreg₁, hproj₁, hsub₁, hold, hgone⟩ := exists_star_step hL hΔ h₀
          fun c' a b hab => by
            rw [heq]
            exact_mod_cast hP c' a b hab
        have hold' : ∀ c' a b, SignPair (Δ₁.fan c') (L c') a b →
            L c' a - L c' b < P + 1 ∨ SignPair (Δ.fan c') (L c') a b :=
          fun c' a b hab => (hold c' a b hab).imp_left fun h1 => lt_of_lt_of_eq h1 heq
        have hlt : (S Δ₁).ncard < (S Δ).ncard := by
          refine Set.ncard_lt_ncard ⟨?_, fun h1 => hgone (h1 (a := ⟨c, a₀, b₀⟩) ⟨h₀, heq⟩).1⟩
            (hfin Δ)
          rintro ⟨c', a, b⟩ ⟨hab, h1⟩
          refine ⟨(hold' c' a b hab).resolve_left fun h2 => ?_, h1⟩
          change L c' a - L c' b = P + 1 at h1
          omega
        obtain ⟨Δ₂, hreg₂, hproj₂, hsub₂, hno⟩ := ihn _ (hn ▸ hlt) Δ₁ hreg₁ (hproj₁ hproj)
          (fun c' a b hab => by
            rcases hold' c' a b hab with h1 | h1
            · push_cast
              omega
            · exact hP c' a b h1) rfl
        exact ⟨Δ₂, hreg₂, hproj₂, fun c' => (hsub₂ c').trans (hsub₁ c'), hno⟩
      · refine ih Δ hΔ hproj fun c a b hab => ?_
        have h1 := hP c a b hab
        have h2 : L c a - L c b ≠ P + 1 := fun h2 => hne ⟨⟨c, a, b⟩, hab, h2⟩
        push_cast at h1
        omega

/-- For an integral linear form on the cells of a regular cone complex, compatible with the faces,
every regular projective subdivision has a regular projective refinement on each cone of which the
form has constant sign. -/
theorem ConeComplex.Subdivision.exists_refinement_constant_sign
    {L : ∀ c : K.Cell, (K.rays c → ℤ) →+ ℤ}
    (hL : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c → ∀ a,
      L c (ConeComplex.faceExtendInt h a) = L d a)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective) :
    ∃ Δ' : K.Subdivision, (∀ c, (Δ'.fan c).IsRegular) ∧ Δ'.IsProjective ∧
      (∀ c, (Δ'.fan c).IsSubdivision (Δ.fan c)) ∧
      ∀ c, ∀ C ∈ (Δ'.fan c).cones, (∀ v ∈ C, 0 ≤ (Δ'.fan c).lattice.realCharacter (L c) v) ∨
        ∀ v ∈ C, (Δ'.fan c).lattice.realCharacter (L c) v ≤ 0 := by
  have hcell : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  have h1 : (⋃ c : K.Cell, (fun p : (K.rays c → ℤ) × (K.rays c → ℤ) => L c p.1 - L c p.2) ''
      {p | SignPair (Δ.fan c) (L c) p.1 p.2}).Finite :=
    Set.finite_iUnion fun c => (SignPair.finite (Δ.fan c) (L c)).image _
  obtain ⟨P, hP⟩ := h1.bddAbove
  obtain ⟨Δ', hreg, hproj', hsub, hno⟩ := exists_no_signPair hL P.toNat Δ hΔ hproj
    fun c a b hab => (hP (Set.mem_iUnion.2 ⟨c, (a, b), hab, rfl⟩)).trans (Int.self_le_toNat P)
  exact ⟨Δ', hreg, hproj', hsub, fun c C hC =>
    forall_nonneg_or_forall_nonpos (hreg c) (hno c) hC⟩

end Complex

end HodgeAtoms

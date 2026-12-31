module

public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective

/-!
# Pairs of rays of a fan, given by primitive lattice vectors

Small facts about the rays of a fan written as `ℝ≥0 a` for a primitive lattice vector `a`, and
about two-dimensional cones `ℝ≥0 a + ℝ≥0 b`: such a cone belongs to a regular fan as soon as both
rays do and one cone contains them, and the sum of its primitive generators is `a + b`.
-/

public section

namespace HodgeAtoms

open TauCeti TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-- A nonzero lattice vector on the ray of a primitive vector is a positive multiple of it. -/
theorem exists_nsmul_eq_of_mem_hull (hi : IsIntegralLattice i) {a w : N} (ha : IsPrimitive a)
    (hw : w ≠ 0) (h : i w ∈ PointedCone.hull ℝ {i a}) : ∃ n : ℕ, 1 ≤ n ∧ w = n • a := by
  obtain ⟨t, ht, htw⟩ := PointedCone.mem_hull_singleton.1 h
  obtain ⟨g, hg⟩ := isPrimitive_def.1 ha
  have h1 : t = (g w : ℝ) := by
    have h2 := congrArg (hi.realCharacter g.toAddMonoidHom) htw
    rw [map_smul, hi.realCharacter_apply, hi.realCharacter_apply] at h2
    simpa [hg] using h2
  have h3 : w = g w • a := hi.injective (by
    rw [map_zsmul, ← htw, h1, Int.cast_smul_eq_zsmul])
  have h4 : 0 ≤ g w := by
    rw [h1] at ht
    exact_mod_cast ht
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h4
  rw [hn, natCast_zsmul] at h3
  exact ⟨n, Nat.one_le_iff_ne_zero.2 fun h0 => hw (by rw [h3, h0, zero_smul]), h3⟩

/-- A primitive vector is determined by its ray. -/
theorem eq_of_hull_singleton_eq (hi : IsIntegralLattice i) {a b : N} (ha : IsPrimitive a)
    (hb : IsPrimitive b) (h : PointedCone.hull ℝ {i a} = PointedCone.hull ℝ {i b}) : a = b := by
  have h1 : i a ∈ PointedCone.hull ℝ {i b} := h ▸ PointedCone.subset_hull rfl
  obtain ⟨t, ht, hta⟩ := PointedCone.mem_hull_singleton.1 h1
  exact hi.eq_of_isPrimitive_of_eq_smul hb ha ht hta.symm

/-- A ray of a fan spanned by a primitive vector `a` is a ray, with primitive generator `a`, of
every cone of the fan containing it. -/
theorem exists_primitiveGenerator_eq {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) {a : N}
    (ha : IsPrimitive a) (hF : PointedCone.hull ℝ {i a} ∈ Φ.cones) (haτ : i a ∈ τ) :
    ∃ ρ : ToricRay τ, primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ = a := by
  have hface := Φ.isFaceOf_of_le hτ hF ((Submodule.span_singleton_le_iff_mem _ _).2 haτ)
  have h0 : i a ≠ 0 := fun h => ha.ne_zero (Φ.lattice.injective (h.trans (map_zero i).symm))
  have hmem : i a ∈ ToricRay.faceEmbedding hface (ToricRay.hullSingleton h0) :=
    (ToricRay.mem_faceEmbedding _ _).2
      ((ToricRay.mem_hullSingleton h0).2 (PointedCone.subset_hull rfl))
  exact ⟨_, ((isPrimitiveGenerator_iff.2 ⟨hmem, ha⟩).eq_primitiveGenerator _ _).symm⟩

/-- The ray of a primitive generator of a cone of a fan is a cone of the fan. -/
theorem hull_primitiveGenerator_mem {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) (ρ : ToricRay τ) :
    PointedCone.hull ℝ {i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ)} ∈ Φ.cones := by
  have hρ := Φ.mem_of_isFaceOf hτ ρ.val.isFaceOf
  have h0 : i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ) ≠ 0 := fun h =>
    primitiveGenerator_ne_zero Φ.lattice (Φ.isToricCone hτ) ρ
      (Φ.lattice.injective (h.trans (map_zero i).symm))
  have h1 := ρ.eq_hull_singleton (Φ.isToricCone hρ).salient
    (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hτ) ρ) h0
  exact h1 ▸ hρ

/-- Two rays of a regular fan lying in a common cone span a cone of the fan. -/
theorem hull_pair_mem (hΦ : Φ.IsRegular) {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) {a b : N}
    (ha : IsPrimitive a) (hb : IsPrimitive b) (hFa : PointedCone.hull ℝ {i a} ∈ Φ.cones)
    (hFb : PointedCone.hull ℝ {i b} ∈ Φ.cones) (haτ : i a ∈ τ) (hbτ : i b ∈ τ) :
    PointedCone.hull ℝ {i a, i b} ∈ Φ.cones := by
  have hreg := Fan.isRegular_iff.1 hΦ _ hτ
  obtain ⟨ρa, hρa⟩ : ∃ ρ : ToricRay τ,
      primitiveGenerator Φ.lattice hreg.toIsToricCone ρ = a :=
    exists_primitiveGenerator_eq hτ ha hFa haτ
  obtain ⟨ρb, hρb⟩ : ∃ ρ : ToricRay τ,
      primitiveGenerator Φ.lattice hreg.toIsToricCone ρ = b :=
    exists_primitiveGenerator_eq hτ hb hFb hbτ
  have h1 := IsRegularCone.faceOrderIso_symm_apply_toPointedCone Φ.lattice hreg {ρa, ρb}
  rw [Set.image_pair, Set.image_pair, hρa, hρb] at h1
  rw [← h1]
  exact Φ.mem_of_isFaceOf hτ ((hreg.faceOrderIso Φ.lattice).symm {ρa, ρb}).isFaceOf

/-- The sum of the primitive generators of a cone spanned by two primitive vectors, neither a
multiple of the other, is the sum of the two vectors. -/
theorem add_eq_sum_primitiveGenerator {a b : N}
    (hσ : PointedCone.hull ℝ {i a, i b} ∈ Φ.cones) (ha : IsPrimitive a) (hb : IsPrimitive b)
    (hab : ∀ n : ℕ, a ≠ n • b) (hba : ∀ n : ℕ, b ≠ n • a) :
    a + b = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl (PointedCone.hull ℝ {i a, i b}))
      (Φ.isToricCone hσ).fg, primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ := by
  classical
  have hT := Φ.isToricCone hσ
  have hgen0 : ∀ ρ : ToricRay (PointedCone.hull ℝ {i a, i b}),
      i (primitiveGenerator Φ.lattice hT ρ) ≠ 0 := fun ρ h =>
    primitiveGenerator_ne_zero Φ.lattice hT ρ (Φ.lattice.injective (h.trans (map_zero i).symm))
  have hamem : i a ∈ PointedCone.hull ℝ {i a, i b} := PointedCone.subset_hull (Or.inl rfl)
  have hbmem : i b ∈ PointedCone.hull ℝ {i a, i b} := PointedCone.subset_hull (Or.inr rfl)
  have hcase : ∀ ρ : ToricRay (PointedCone.hull ℝ {i a, i b}),
      primitiveGenerator Φ.lattice hT ρ = a ∨ primitiveGenerator Φ.lattice hT ρ = b := by
    intro ρ
    have hp := primitiveGenerator_mem Φ.lattice hT ρ
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 (ρ.val.isFaceOf.le hp)
    change (s : ℝ) • i a + (t : ℝ) • i b = _ at hst
    rcases s.2.eq_or_lt with hs | hs
    · rcases t.2.eq_or_lt with ht | ht
      · refine absurd ?_ (hgen0 ρ)
        rw [← hst]
        change (0 : ℝ) = (s : ℝ) at hs
        change (0 : ℝ) = (t : ℝ) at ht
        rw [← hs, ← ht, zero_smul, zero_smul, add_zero]
      · right
        have h1 : i b ∈ ρ := ρ.val.isFaceOf.mem_of_smul_add_mem hbmem
          (Submodule.smul_mem _ s hamem) ht (by
            rw [add_comm]
            exact hst.symm ▸ hp)
        exact ((isPrimitiveGenerator_iff.2 ⟨h1, hb⟩).eq_primitiveGenerator _ _).symm
    · left
      have h1 : i a ∈ ρ := ρ.val.isFaceOf.mem_of_smul_add_mem hamem
        (Submodule.smul_mem _ t hbmem) hs (hst.symm ▸ hp)
      exact ((isPrimitiveGenerator_iff.2 ⟨h1, ha⟩).eq_primitiveGenerator _ _).symm
  have hinj : ∀ ρ ρ' : ToricRay (PointedCone.hull ℝ {i a, i b}),
      primitiveGenerator Φ.lattice hT ρ = primitiveGenerator Φ.lattice hT ρ' → ρ = ρ' := by
    intro ρ ρ' h
    refine toricRay_eq_of_toPointedCone_eq hT ?_
    rw [ρ.eq_hull_singleton (hT.of_isFaceOf ρ.val.isFaceOf).salient
        (primitiveGenerator_mem Φ.lattice hT ρ) (hgen0 ρ),
      ρ'.eq_hull_singleton (hT.of_isFaceOf ρ'.val.isFaceOf).salient
        (primitiveGenerator_mem Φ.lattice hT ρ') (hgen0 ρ'), h]
  have hatt : ∀ x y : N, IsPrimitive x → IsPrimitive y → (∀ n : ℕ, x ≠ n • y) →
      i x ∈ PointedCone.hull ℝ {i a, i b} →
      (∀ ρ, primitiveGenerator Φ.lattice hT ρ = x ∨ primitiveGenerator Φ.lattice hT ρ = y) →
      ∃ ρ, primitiveGenerator Φ.lattice hT ρ = x := by
    intro x y hx hy hxy hxm hc
    by_contra! hno
    have h1 : PointedCone.hull ℝ {i a, i b} ≤ PointedCone.hull ℝ {i y} := by
      rw [← hT.hull_primitiveGenerator Φ.lattice]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      rw [(hc ρ).resolve_left (hno ρ)]
      exact PointedCone.subset_hull rfl
    obtain ⟨n, -, hn⟩ := exists_nsmul_eq_of_mem_hull Φ.lattice hy hx.ne_zero (h1 hxm)
    exact hxy n hn
  obtain ⟨ρa, hρa⟩ := hatt a b ha hb hab hamem hcase
  obtain ⟨ρb, hρb⟩ := hatt b a hb ha hba hbmem fun ρ => (hcase ρ).symm
  have hne : ρa ≠ ρb := by
    rintro rfl
    exact hab 1 ((hρa.symm.trans hρb).trans (one_smul ℕ b).symm)
  have hs : ToricRay.faceFinset (PointedCone.IsFaceOf.refl (PointedCone.hull ℝ {i a, i b}))
      (Φ.isToricCone hσ).fg = {ρa, ρb} := by
    ext ρ
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ => ?_, fun _ => (ToricRay.mem_faceFinset _ _).2 ρ.val.isFaceOf.le⟩
    rcases hcase ρ with h | h
    · exact Or.inl (hinj _ _ (h.trans hρa.symm))
    · exact Or.inr (hinj _ _ (h.trans hρb.symm))
  rw [hs, Finset.sum_pair hne]
  exact (congrArg₂ (· + ·) hρa hρb).symm

/-- In a cone with one more generator `x + y`, a vector `x` spanning a face not containing `y`
already lies in the cone spanned by the old generators. -/
theorem mem_of_mem_sup_hull_add {τ γ : PointedCone ℝ V} {x y : V}
    (hF : (PointedCone.hull ℝ {x}).IsFaceOf τ) (hγ : γ ≤ τ) (hy : y ∈ τ)
    (hyx : y ∉ PointedCone.hull ℝ {x}) (hx : x ∈ γ ⊔ PointedCone.hull ℝ {x + y}) : x ∈ γ := by
  obtain ⟨g, hg, z, hz, hgz⟩ := Submodule.mem_sup.1 hx
  obtain ⟨s, hs, rfl⟩ := PointedCone.mem_hull_singleton.1 hz
  have hxx : x ∈ PointedCone.hull ℝ {x} := PointedCone.subset_hull rfl
  rcases hs.eq_or_lt with h | h
  · rw [← h, zero_smul, add_zero] at hgz
    exact hgz ▸ hg
  · refine absurd (hF.mem_of_smul_add_mem hy (y := g + s • x)
      (τ.add_mem (hγ hg) (PointedCone.smul_mem _ hs (hF.le hxx))) h ?_) hyx
    have h1 : s • y + (g + s • x) = x := by
      refine Eq.trans ?_ hgz
      rw [smul_add]
      abel
    rw [h1]
    exact hxx

end HodgeAtoms

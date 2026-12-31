module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_injective
import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective.local_basic_fraction
import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective.power_in_span
import HodgeAtoms.Nodes.def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective.glue_fractions
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-!
# Sections of the local-fraction sheaf over `D₊(f)` are fractions `a / f ^ r`

Let `A` be an `ℕ`-graded commutative ring, `f ∈ A_m` with `m > 0`, and `s` a section over
`D₊(f)` of the degree-`n` local-fraction sheaf on `Proj A`. Then `s = a / f ^ r` pointwise for
some `a ∈ A_{n + r m}`.

Locally `s = b_x / h_x` on `D₊(h_x) ∋ x`; the affine open `D₊(f)` is quasi-compact, so finitely
many `D₊(h_i)` cover it. On overlaps the fractions agree pointwise, hence
`(h_i h_j) ^ M (b_i h_j - b_j h_i) = 0`. Writing `f ^ R = Σ c_i h_i ^ (M + 1)` glues the
numerators to `a = Σ c_i b_i h_i ^ M` with `a / f ^ R = b_j / h_j` on each `D₊(h_j)`.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective"]
theorem proj_localFractions_basicOpen_eq_fraction
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) {f : A} {m : ℕ}
    (hm : 0 < m) (hf : f ∈ 𝒜 m)
    (s : (Proj.twistingSheaf 𝒜 n).val.obj
      (op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    ∃ r : ℕ, 0 ≤ n + r * m ∧ ∃ a : A, a ∈ 𝒜 (n + r * m).toNat ∧
      ∀ x : ProjectiveSpectrum.basicOpen 𝒜 f,
        s.1 x = Localization.awayLift
          (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
          (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
            (⟨f, (ProjectiveSpectrum.mem_basicOpen 𝒜 f x.1).1 x.2⟩ :
              x.1.asHomogeneousIdeal.toIdeal.primeCompl))
          (Localization.mk a ⟨f ^ r, r, rfl⟩) := by
  classical
  -- the canonical map `A_g → A_y` on a fraction `a / g ^ r`
  have hlift : ∀ (g : A) (y : ProjectiveSpectrum 𝒜) (hg : g ∉ y.asHomogeneousIdeal) (a : A)
      (r : ℕ), Localization.awayLift
        (algebraMap A (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)) g
        (IsLocalization.map_units (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)
          (⟨g, hg⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl))
        (Localization.mk a ⟨g ^ r, r, rfl⟩) =
      Localization.mk a (⟨g ^ r, fun hgr => hg (y.isPrime.mem_of_pow_mem _ hgr)⟩ :
        y.asHomogeneousIdeal.toIdeal.primeCompl) := by
    intro g y hg a r
    rw [Localization.mk_eq_mk' (M := y.asHomogeneousIdeal.toIdeal.primeCompl),
      IsLocalization.eq_mk'_iff_mul_eq]
    have hspec := IsLocalization.mk'_spec (Localization.Away g) a
      (⟨g ^ r, r, rfl⟩ : Submonoid.powers g)
    rw [← Localization.mk_eq_mk'] at hspec
    have := congrArg (Localization.awayLift
      (algebraMap A (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)) g
      (IsLocalization.map_units (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)
        (⟨g, hg⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl))) hspec
    rw [map_mul] at this
    simpa only [Localization.awayLift, IsLocalization.Away.lift_eq] using this
  -- (1) local fractions `s = b_x / h_x` on `D₊(h_x) ∋ x`
  choose e he hne h b hh hb hhx hsub hs using fun x => localBasicFraction 𝒜 n hm hf s x
  -- (2) `D₊(f)` is quasi-compact, so finitely many `D₊(h_x)` cover it
  have hcpt : IsCompact (ProjectiveSpectrum.basicOpen 𝒜 f : Set (ProjectiveSpectrum 𝒜)) :=
    (Proj.isAffineOpen_basicOpen 𝒜 f hf hm).isCompact
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover
    (fun x : ProjectiveSpectrum.basicOpen 𝒜 f =>
      (ProjectiveSpectrum.basicOpen 𝒜 (h x) : Set (ProjectiveSpectrum 𝒜)))
    (fun x => (ProjectiveSpectrum.basicOpen 𝒜 (h x)).isOpen)
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hhx ⟨y, hy⟩⟩)
  set N := t.card
  let idx : Fin N → ProjectiveSpectrum.basicOpen 𝒜 f := fun i => (t.equivFin.symm i).1
  have hcov : ∀ y : ProjectiveSpectrum 𝒜, f ∉ y.asHomogeneousIdeal →
      ∃ i, h (idx i) ∉ y.asHomogeneousIdeal := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
    refine ⟨t.equivFin ⟨x, hxt⟩, ?_⟩
    simpa [idx] using hyx
  -- (3) the local fractions agree on overlaps, so they agree in `A_{h_i h_j}`
  have hpair : ∀ i j : Fin N, ∃ k : ℕ, (h (idx i) * h (idx j)) ^ k *
      (b (idx i) * h (idx j) - b (idx j) * h (idx i)) = 0 := by
    intro i j
    have hdeg : b (idx i) * h (idx j) - b (idx j) * h (idx i) ∈
        𝒜 (n + ((1 : ℕ) : ℤ) * ((e (idx i) + e (idx j) : ℕ) : ℤ)).toNat := by
      have h₁ := SetLike.mul_mem_graded (hb (idx i)) (hh (idx j))
      have h₂ := SetLike.mul_mem_graded (hb (idx j)) (hh (idx i))
      have hne₁ := hne (idx i)
      have hne₂ := hne (idx j)
      rw [show (n + e (idx i)).toNat + e (idx j) =
        (n + ((1 : ℕ) : ℤ) * ((e (idx i) + e (idx j) : ℕ) : ℤ)).toNat by push_cast; omega] at h₁
      rw [show (n + e (idx j)).toNat + e (idx i) =
        (n + ((1 : ℕ) : ℤ) * ((e (idx i) + e (idx j) : ℕ) : ℤ)).toNat by push_cast; omega] at h₂
      exact sub_mem h₁ h₂
    have key := proj_fraction_eq_zero_of_forall_localization_eq_zero 𝒜 n
      (by have := he (idx i); omega) (SetLike.mul_mem_graded (hh (idx i)) (hh (idx j))) 1
      (by have := hne (idx i); push_cast; omega) hdeg ?_
    · rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at key
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := key
      exact ⟨k, hk⟩
    intro y hy
    rw [hlift _ _ hy]
    have hyi : h (idx i) ∉ y.asHomogeneousIdeal := fun hi => hy (Ideal.mul_mem_right _ _ hi)
    have hyj : h (idx j) ∉ y.asHomogeneousIdeal := fun hj => hy (Ideal.mul_mem_left _ _ hj)
    have ei := hs (idx i) ⟨y, hyi⟩
    have ej := hs (idx j) ⟨y, hyj⟩
    have heq := ei.symm.trans ej
    rw [Localization.mk_eq_mk_iff, Localization.r_eq_r'] at heq
    obtain ⟨c, hc⟩ := heq
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
    refine ⟨c, ?_⟩
    dsimp only at hc
    linear_combination hc
  choose K hK using hpair
  let M : ℕ := Finset.univ.sup fun p : Fin N × Fin N => K p.1 p.2
  have hcompat : ∀ i j : Fin N, (h (idx i) * h (idx j)) ^ M *
      (b (idx i) * h (idx j) - b (idx j) * h (idx i)) = 0 := by
    intro i j
    have hle : K i j ≤ M :=
      Finset.le_sup (f := fun p : Fin N × Fin N => K p.1 p.2) (Finset.mem_univ (i, j))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hK, mul_zero]
  -- (4) a power of `f` in the span of the `h_i ^ (M + 1)`
  obtain ⟨R, hR, c, hrep, hc⟩ := proj_pow_mem_span_of_forall_not_mem 𝒜 hm hf
    (fun i => (M + 1) * e (idx i)) (fun i => Nat.mul_pos (Nat.succ_pos M) (he (idx i)))
    (fun i => h (idx i) ^ (M + 1))
    (fun i => by simpa [smul_eq_mul] using SetLike.pow_mem_graded (M + 1) (hh (idx i)))
    (fun y hy => by
      obtain ⟨i, hi⟩ := hcov y hy
      exact ⟨i, fun hp => hi (y.isPrime.mem_of_pow_mem _ hp)⟩) n.natAbs
  have hRm : R ≤ R * m := Nat.le_mul_of_pos_right R hm
  have hnR : 0 ≤ n + ((R * m : ℕ) : ℤ) := by omega
  -- (5) glue the numerators, viewing the grading as one by `ℤ`-submodules
  let 𝒜' : ℕ → Submodule ℤ A := fun i =>
    { carrier := 𝒜 i
      add_mem' := add_mem
      zero_mem' := zero_mem (𝒜 i)
      smul_mem' := fun z _ hx => zsmul_mem hx z }
  let _ : SetLike.GradedMonoid 𝒜' :=
    { one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := 𝒜) ha hb }
  let _ : DirectSum.Decomposition 𝒜' :=
    { decompose' := fun a => (DirectSum.decompose 𝒜 a : DirectSum ℕ fun i => 𝒜 i)
      left_inv := DirectSum.Decomposition.left_inv (ℳ := 𝒜)
      right_inv := DirectSum.Decomposition.right_inv (ℳ := 𝒜) }
  let _ : GradedAlgebra 𝒜' := {}
  obtain ⟨ha, hmain, -⟩ := glueFractions 𝒜' n hm hf (fun i => e (idx i)) (fun i => he (idx i))
    (fun i => hne (idx i)) (fun i => h (idx i)) (fun i => b (idx i)) (fun i => hh (idx i))
    (fun i => hb (idx i)) hcompat hnR c hc hrep
  refine ⟨R, by push_cast at hnR; exact hnR, ∑ i, c i * b (idx i) * h (idx i) ^ M, ?_, ?_⟩
  · rw [show n + (R : ℤ) * m = n + ((R * m : ℕ) : ℤ) by push_cast; ring]
    exact ha
  intro x
  obtain ⟨j, hj⟩ := hcov x.1 x.2
  rw [hlift f x.1 ((ProjectiveSpectrum.mem_basicOpen 𝒜 f x.1).1 x.2)]
  refine (hs (idx j) ⟨x.1, hj⟩).trans ?_
  rw [Localization.mk_eq_mk_iff, Localization.r_eq_r']
  refine ⟨⟨h (idx j) ^ M, fun hp => hj (x.1.isPrime.mem_of_pow_mem _ hp)⟩, ?_⟩
  dsimp only
  linear_combination -hmain j

end HodgeAtoms

end

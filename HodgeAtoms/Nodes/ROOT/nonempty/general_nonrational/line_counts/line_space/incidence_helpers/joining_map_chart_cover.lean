module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import Mathlib.AlgebraicGeometry.ResidueField

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The complementary standard source charts together with the complementary standard
Grassmannian charts cover `Inc` for the joining-line map. -/
@[blueprint "line_space_joining_map_chart_cover"]
theorem line_space_joining_map_chart_cover
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    ∀ (j : Inc ⟶ G),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j →
      ∀ z : Inc,
        ∃ (i₀ i₁ : Fin 6) (e : Fin (Module.finrank ℂ V - 2) → Fin 6),
          i₀ ≠ i₁ ∧ Function.Injective e ∧ (∀ k, e k ≠ i₀ ∧ e k ≠ i₁) ∧
          ∃ (s t : Fin 6), (s = i₀ ∨ s = i₁) ∧ (t = i₀ ∨ t = i₁) ∧
            let q := fun k => b (e k)
            let c := Module.Grassmannian.chartι (R := ℂ) q
            let U : G.Opens := ⟨Set.range c.base, c.isOpenEmbedding.isOpen_range⟩
            let p₁ : Inc ⟶ P5 := openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5
            let p₂ : Inc ⟶ P5 := openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5
            let 𝒜 := homogeneousSubmodule (Fin 6) (ULift ℤ)
            let sndP : P5 ⟶ Proj 𝒜 :=
              CategoryTheory.Limits.pullback.snd (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
                (terminal.from (Proj 𝒜))
            let Wstd : Inc.Opens :=
              ((p₁ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s)) ⊓
                ((p₂ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X t))
            let W : Inc.Opens := Wstd ⊓ j ⁻¹ᵁ U
            z ∈ W := by
  intro G P5 toBaseP5 Prod diag Uopen Inc openImm j hj z
  classical
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨φ, hφ⟩ := AlgebraicGeometry.Spec.map_surjective
    (Inc.fromSpecResidueField z ≫ openImm ≫
      CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5)
  letI : Algebra ℂ ↥(Inc.residueField z) := φ.hom.toAlgebra
  haveI : Module.Finite ↥(Inc.residueField z)
      (↥(Inc.residueField z) ⊗[ℂ] V) :=
    Module.Finite.of_basis (b.baseChange ↥(Inc.residueField z))
  have key : ∀ (p : AlgebraicGeometry.Spec (CommRingCat.of ↥(Inc.residueField z)) ⟶ P5),
      p ≫ toBaseP5 = AlgebraicGeometry.Spec.map φ →
      ∃ (w : Fin 6 → ↥(Inc.residueField z))
        (hw : Ideal.span (Set.range w) = ⊤),
        p = projectiveCoordinatePoint w hw := by
    intro p hp
    obtain ⟨s, hs, hcoord⟩ := projective_local_coordinates p hp
    obtain ⟨r, hrs, hr0⟩ : ∃ r ∈ s, r ≠ 0 := by
      by_contra h
      push Not at h
      have h1mem : (1 : ↥(Inc.residueField z)) ∈ Ideal.span s := by
        rw [hs]; exact Submodule.mem_top
      have hle : Ideal.span s ≤ ⊥ := Ideal.span_le.mpr (fun a ha => by
        simp [h a ha])
      have h10 : (1 : ↥(Inc.residueField z)) = 0 := by simpa using hle h1mem
      exact one_ne_zero h10
    obtain ⟨w0, hw0, hloc⟩ := hcoord ⟨r, hrs⟩
    let φret : Localization.Away r →ₐ[ℂ] ↥(Inc.residueField z) :=
      IsLocalization.Away.liftAlgHom r (f := AlgHom.id ℂ ↥(Inc.residueField z))
        (isUnit_iff_ne_zero.mpr hr0)
    have hw : Ideal.span (Set.range fun i => φret (w0 i)) = ⊤ := by
      have hrange : Set.range (fun i => φret (w0 i)) =
          φret.toRingHom '' Set.range w0 := by ext a; simp
      rw [hrange, ← Ideal.map_span, hw0, Ideal.map_top]
    refine ⟨fun i => φret (w0 i), hw, ?_⟩
    have hfactor : (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ↥(Inc.residueField z)))) =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom φret.toRingHom) ≫
          AlgebraicGeometry.Spec.map
            (CommRingCat.ofHom (algebraMap ↥(Inc.residueField z) (Localization.Away r))) := by
      rw [← AlgebraicGeometry.Spec.map_id, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext a
      simp [φret]
    calc p = AlgebraicGeometry.Spec.map (CommRingCat.ofHom φret.toRingHom) ≫
            AlgebraicGeometry.Spec.map
              (CommRingCat.ofHom (algebraMap ↥(Inc.residueField z)
                (Localization.Away r))) ≫ p := by
          rw [← Category.assoc, ← hfactor, Category.id_comp]
      _ = AlgebraicGeometry.Spec.map (CommRingCat.ofHom φret.toRingHom) ≫
            projectiveCoordinatePoint w0 hw0 := by
          simpa only [Category.assoc] using congrArg
            (fun f => AlgebraicGeometry.Spec.map (CommRingCat.ofHom φret.toRingHom) ≫ f) hloc
      _ = projectiveCoordinatePoint (fun i => φret (w0 i)) hw :=
          projectiveCoordinatePoint_map φret w0 hw0 hw
  let p₁ : AlgebraicGeometry.Spec (CommRingCat.of ↥(Inc.residueField z)) ⟶ P5 :=
    Inc.fromSpecResidueField z ≫ openImm ≫
      CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5
  let p₂ : AlgebraicGeometry.Spec (CommRingCat.of ↥(Inc.residueField z)) ⟶ P5 :=
    Inc.fromSpecResidueField z ≫ openImm ≫
      CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5
  have hp₁ : p₁ ≫ toBaseP5 = AlgebraicGeometry.Spec.map φ := by
    simpa [p₁, Category.assoc] using hφ.symm
  have hp₂ : p₂ ≫ toBaseP5 = AlgebraicGeometry.Spec.map φ := by
    have h₁₂ : p₁ ≫ toBaseP5 = p₂ ≫ toBaseP5 := by
      have hcond :
          CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
            CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5 ≫ toBaseP5 :=
        CategoryTheory.Limits.pullback.condition
      simpa [p₁, p₂, Category.assoc] using
        congrArg (fun f => (Inc.fromSpecResidueField z ≫ openImm) ≫ f) hcond
    exact h₁₂.symm.trans hp₁
  obtain ⟨x, hx, hpx⟩ := key p₁ hp₁
  obtain ⟨y, hy, hpy⟩ := key p₂ hp₂
  obtain ⟨N, hNsub, hNj⟩ := hj.elim ↥(Inc.residueField z) x y hx hy
    (Inc.fromSpecResidueField z) hpx hpy
  have hxne : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    have hle : Ideal.span (Set.range x) ≤ ⊥ := Ideal.span_le.mpr (fun a ha => by
      obtain ⟨i, rfl⟩ := ha; simp [h i])
    have h1mem : (1 : ↥(Inc.residueField z)) ∈ Ideal.span (Set.range x) := by
      rw [hx]; exact Submodule.mem_top
    have h10 : (1 : ↥(Inc.residueField z)) = 0 := by simpa using hle h1mem
    exact one_ne_zero h10
  have hminor : ∃ i₀ i₁ : Fin 6, i₀ ≠ i₁ ∧ x i₀ * y i₁ - x i₁ * y i₀ ≠ 0 := by
    by_contra hcon
    have hmin : ∀ i j : Fin 6, x i * y j - x j * y i = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · by_contra hne
        exact hcon ⟨i, j, hij, hne⟩
    obtain ⟨i0, hi0⟩ := hxne
    have hy_eq : ∀ j, y j = (y i0 / x i0) * x j := by
      intro j
      have h := sub_eq_zero.mp (hmin i0 j)
      calc y j = (x i0)⁻¹ * (x i0 * y j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hi0, one_mul]
        _ = (x i0)⁻¹ * (x j * y i0) := by rw [h]
        _ = (y i0 / x i0) * x j := by rw [div_eq_mul_inv]; ring
    have hY : (∑ i, y i ⊗ₜ[ℂ] b i) =
        (y i0 / x i0) • (∑ i, x i ⊗ₜ[ℂ] b i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hy_eq j, ← smul_eq_mul, TensorProduct.smul_tmul']
    have htens : Module.finrank ↥(Inc.residueField z)
        (↥(Inc.residueField z) ⊗[ℂ] V) = 6 := by
      have h := Module.finrank_eq_card_basis (b.baseChange ↥(Inc.residueField z))
      simpa using h
    have hfin2 : Module.finrank ↥(Inc.residueField z)
        ↥(Submodule.span ↥(Inc.residueField z)
          {∑ i, x i ⊗ₜ[ℂ] b i, ∑ i, y i ⊗ₜ[ℂ] b i}) = 2 := by
      have h := Module.Grassmannian.finrank_toSubmodule N
      rw [hNsub, htens, hV] at h
      simpa using h
    have hspanle : Submodule.span ↥(Inc.residueField z)
          {∑ i, x i ⊗ₜ[ℂ] b i, ∑ i, y i ⊗ₜ[ℂ] b i} ≤
        Submodule.span ↥(Inc.residueField z) {∑ i, x i ⊗ₜ[ℂ] b i} := by
      apply Submodule.span_le.mpr
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact Submodule.subset_span rfl
      · rw [hY]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfinle : Module.finrank ↥(Inc.residueField z)
        ↥(Submodule.span ↥(Inc.residueField z)
          {∑ i, x i ⊗ₜ[ℂ] b i, ∑ i, y i ⊗ₜ[ℂ] b i}) ≤ 1 := by
      refine le_trans (Submodule.finrank_mono hspanle) ?_
      by_cases hX0 : (∑ i, x i ⊗ₜ[ℂ] b i) = 0
      · have hbot : Submodule.span ↥(Inc.residueField z)
            {(0 : ↥(Inc.residueField z) ⊗[ℂ] V)} = ⊥ :=
          Submodule.span_singleton_eq_bot.mpr rfl
        rw [hX0, hbot, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hX0]
    rw [hfin2] at hfinle
    exact absurd hfinle (by norm_num)
  obtain ⟨i₀, i₁, hi01, hdet⟩ := hminor
  obtain ⟨s, hs01, hsx⟩ : ∃ s, (s = i₀ ∨ s = i₁) ∧ x s ≠ 0 := by
    by_cases h0 : x i₀ ≠ 0
    · exact ⟨i₀, Or.inl rfl, h0⟩
    · refine ⟨i₁, Or.inr rfl, ?_⟩
      intro h1
      exact hdet (by simp [not_ne_iff.mp h0, h1])
  obtain ⟨t, ht01, hty⟩ : ∃ t, (t = i₀ ∨ t = i₁) ∧ y t ≠ 0 := by
    by_cases h0 : y i₀ ≠ 0
    · exact ⟨i₀, Or.inl rfl, h0⟩
    · refine ⟨i₁, Or.inr rfl, ?_⟩
      intro h1
      exact hdet (by simp [not_ne_iff.mp h0, h1])
  have hcard : Fintype.card {i : Fin 6 // ¬ (i = i₀ ∨ i = i₁)} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq_or_eq_of_ne hi01]
  let τ : {i : Fin 6 // ¬ (i = i₀ ∨ i = i₁)} ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let e : Fin (Module.finrank ℂ V - 2) → Fin 6 :=
    fun k => (τ.symm (finCongr (by omega : Module.finrank ℂ V - 2 = 4) k)).1
  have heinj : Function.Injective e :=
    (Subtype.val_injective.comp τ.symm.injective).comp
      (finCongr (by omega : Module.finrank ℂ V - 2 = 4)).injective
  have heavoid : ∀ k, e k ≠ i₀ ∧ e k ≠ i₁ := fun k =>
    not_or.mp (τ.symm (finCongr (by omega : Module.finrank ℂ V - 2 = 4) k)).2
  have hesurj : ∀ i, i ≠ i₀ → i ≠ i₁ → ∃ k, e k = i := by
    intro i h0 h1
    refine ⟨(finCongr (by omega : Module.finrank ℂ V - 2 = 4)).symm (τ ⟨i, ?_⟩), ?_⟩
    · simp [h0, h1]
    · simp [e]
  set Bv := b.baseChange ↥(Inc.residueField z) with hBv
  have hcoord : ∀ (w : Fin 6 → ↥(Inc.residueField z)) (i : Fin 6),
      Bv.coord i (∑ j, w j • Bv j) = w i := by
    intro w i
    rw [map_sum, Finset.sum_eq_single i]
    · simp [Module.Basis.coord_apply]
    · intro j _ hji
      simp [Module.Basis.coord_apply, hji]
    · simp
  have hcoordX : ∀ i, Bv.coord i (∑ j, x j ⊗ₜ[ℂ] b j) = x i := by
    intro i
    have hsum : (∑ j, x j ⊗ₜ[ℂ] b j) = ∑ j, x j • Bv j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hBv, Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hsum]; exact hcoord x i
  have hcoordY : ∀ i, Bv.coord i (∑ j, y j ⊗ₜ[ℂ] b j) = y i := by
    intro i
    have hsum : (∑ j, y j ⊗ₜ[ℂ] b j) = ∑ j, y j • Bv j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hBv, Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hsum]; exact hcoord y i
  have hcoordlin : ∀ (c : Fin (Module.finrank ℂ V - 2) → ↥(Inc.residueField z))
      (i : Fin 6), i = i₀ ∨ i = i₁ →
      Bv.coord i (Fintype.linearCombination ↥(Inc.residueField z)
        (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) c) = 0 := by
    intro c i hi
    rw [Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hki : Bv.coord i ((1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) = 0 := by
      have hne : e k ≠ i := by
        rcases hi with rfl | rfl
        · exact (heavoid k).1
        · exact (heavoid k).2
      have h1 : (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k) = Bv (e k) := by
        rw [hBv, Module.Basis.baseChange_apply]
      rw [h1]
      simp [Module.Basis.coord_apply, hne]
    simp [hki]
  have hchart : N ∈ Module.Grassmannian.chart ↥(Inc.residueField z)
      (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) := by
    rw [Module.Grassmannian.mem_chart_iff]
    have hinj : Function.Injective
        (N.toSubmodule.mkQ ∘ₗ Fintype.linearCombination ↥(Inc.residueField z)
          (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k))) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have hmem : Fintype.linearCombination ↥(Inc.residueField z)
          (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) c ∈
          N.toSubmodule := by
        have h0 : N.toSubmodule.mkQ (Fintype.linearCombination
            ↥(Inc.residueField z)
            (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) c) = 0 := hc
        rw [Submodule.mkQ_apply] at h0
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      rw [hNsub, Submodule.mem_span_pair] at hmem
      obtain ⟨a, b0, hab⟩ := hmem
      have h0eq : a * x i₀ + b0 * y i₀ = 0 := by
        have h := congrArg (Bv.coord i₀) hab
        simp only [map_add, map_smul, smul_eq_mul] at h
        rw [hcoordX, hcoordY, hcoordlin c i₀ (Or.inl rfl)] at h
        exact h
      have h1eq : a * x i₁ + b0 * y i₁ = 0 := by
        have h := congrArg (Bv.coord i₁) hab
        simp only [map_add, map_smul, smul_eq_mul] at h
        rw [hcoordX, hcoordY, hcoordlin c i₁ (Or.inr rfl)] at h
        exact h
      have ha0 : a = 0 := by
        have hD : a * (x i₀ * y i₁ - x i₁ * y i₀) = 0 := by
          linear_combination (y i₁) * h0eq - (y i₀) * h1eq
        exact (mul_eq_zero.mp hD).resolve_right hdet
      have hb00 : b0 = 0 := by
        have hD : b0 * (x i₀ * y i₁ - x i₁ * y i₀) = 0 := by
          linear_combination (-(x i₁)) * h0eq + (x i₀) * h1eq
        exact (mul_eq_zero.mp hD).resolve_right hdet
      have hlin0 : Fintype.linearCombination ↥(Inc.residueField z)
          (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) c = 0 := by
        rw [← hab, ha0, hb00]; simp
      have hind : LinearIndependent ↥(Inc.residueField z)
          (fun k => (1 : ↥(Inc.residueField z)) ⊗ₜ[ℂ] b (e k)) := by
        have h := Bv.linearIndependent.comp e heinj
        simpa [hBv, Module.Basis.baseChange_apply, Function.comp_def] using h
      rw [Fintype.linearCombination_apply] at hlin0
      funext k
      exact (Fintype.linearIndependent_iff.mp hind) c hlin0 k
    have hfin : Module.finrank ↥(Inc.residueField z)
        (Fin (Module.finrank ℂ V - 2) → ↥(Inc.residueField z)) =
        Module.finrank ↥(Inc.residueField z)
          ((↥(Inc.residueField z) ⊗[ℂ] V) ⧸ N.toSubmodule) := by
      simp [Module.finrank_fintype_fun_eq_card, Module.Grassmannian.finrank_quotient]
    exact ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  obtain ⟨pt⟩ : Nonempty ↥(AlgebraicGeometry.Spec
      (CommRingCat.of ↥(Inc.residueField z))) := by infer_instance
  have hgpt : Inc.fromSpecResidueField z pt = z :=
    AlgebraicGeometry.Scheme.fromSpecResidueField_apply z pt
  have hmemcoord : ∀ (w : Fin 6 → ↥(Inc.residueField z))
      (hw : Ideal.span (Set.range w) = ⊤) (q : Inc ⟶ P5)
      (hg : Inc.fromSpecResidueField z ≫ q = projectiveCoordinatePoint w hw)
      (s : Fin 6), w s ≠ 0 →
      z ∈ (q ≫ CategoryTheory.Limits.pullback.snd
          (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
          (terminal.from
            (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 6) (ULift ℤ))))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (homogeneousSubmodule (Fin 6) (ULift ℤ))
          (MvPolynomial.X s) := by
    intro w hw q hg s hs
    have hpt : pt ∈ ((Inc.fromSpecResidueField z ≫ q) ≫
        CategoryTheory.Limits.pullback.snd
          (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
          (terminal.from
            (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 6) (ULift ℤ))))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (homogeneousSubmodule (Fin 6) (ULift ℤ))
          (MvPolynomial.X s) := by
      rw [hg, projectiveCoordinatePoint_snd_preimage_basicOpen_eq_top w hw s
        (isUnit_iff_ne_zero.mpr hs)]
      exact TopologicalSpace.Opens.mem_top pt
    rw [← hgpt]
    exact hpt
  have hm1 := hmemcoord x hx (openImm ≫
    CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5)
    (by simpa only [Category.assoc] using hpx) s hsx
  have hm2 := hmemcoord y hy (openImm ≫
    CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5)
    (by simpa only [Category.assoc] using hpy) t hty
  have hmemj : j z ∈ AlgebraicGeometry.Scheme.Hom.opensRange
      (Module.Grassmannian.chartι (R := ℂ) (fun k => b (e k))) := by
    have h := (Module.Grassmannian.toSchemeHom_apply_mem_opensRange_chartι_iff
      N (fun k => b (e k)) pt).mpr hchart
    rw [← hNj] at h
    simpa only [AlgebraicGeometry.Scheme.Hom.comp_apply, hgpt] using h
  rw [AlgebraicGeometry.Scheme.Hom.mem_opensRange] at hmemj
  obtain ⟨pt', hpt'⟩ := hmemj
  have hmj : j z ∈ Set.range
      (Module.Grassmannian.chartι (R := ℂ) (fun k => b (e k))).base :=
    ⟨pt', hpt'⟩
  refine ⟨i₀, i₁, e, hi01, heinj, heavoid, s, t, hs01, ht01, ?_⟩
  exact ⟨⟨hm1, hm2⟩, hmj⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.cone_facts
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.EpiMono

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A positive additive real functional on the blowup chamber cone `Ct`, extension of the
ample curve energy on `QW` by half the fibre energy on each generator, with finite sublevel
sets in `Ct` and the resulting bound on subtractions of the generators. -/
theorem masterFourierBlowupEquiv_exists_energy (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Ct := lat.2.1.2.2
    ∃ e : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℝ,
      (∀ l ∈ Ct, l ≠ 0 → 0 < e l) ∧
      (∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite) ∧
      (∀ l ∈ Ct, ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j →
        l - (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) ∉ Ct) := by
  intro lat Ct
  obtain ⟨hQle, hsCt, hqCt, hyQ, hsumQ, hdecomp, hgQ0, hwtS, hwtq⟩ :=
    masterFourierBlowupEquiv_coneFacts X I r hr codimension g
  -- The centre blowup structure map and its (proper) ample energy.
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S)) := by
    infer_instance
  haveI : IsProper (X.over ⊗ Pline).hom := by
    rw [← Over.w (fst X.over Pline)]
    change IsProper ((pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S)) ≫ X.over.hom)
    infer_instance
  haveI : IsProper (C[X.over,I].blowUpπ) := by
    let := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Wmap : C[X.over,I].blowUp ⟶ S := C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom
  haveI : IsProper Wmap := by
    dsimp only [Wmap]
    infer_instance
  have hcoord_inj : Function.Injective lat.1.2.1 :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
  have hQW : lat.2.1.1 = (effectiveNumericalCurveClasses Wmap).map lat.1.2.1 := rfl
  obtain ⟨δ₀, hδ₀mem, hδ₀⟩ : ∃ δ ∈ effectiveNumericalCurveClasses Wmap,
      lat.1.2.1 δ = (0, ![0, 1, 0]) := by
    rw [hQW] at hyQ
    exact AddSubmonoid.mem_map.mp hyQ
  have hposfin := ampleCurveEnergy_pos_and_finite Wmap ω
  have hε0 : 0 < ampleCurveEnergy Wmap ω δ₀ := by
    apply hposfin.1 ⟨δ₀, hδ₀mem⟩
    intro h
    have h0 : δ₀ = 0 := congrArg Subtype.val h
    rw [h0, map_zero] at hδ₀
    have h1 := congrFun (congrArg Prod.snd hδ₀) 1
    simp at h1
  -- The map combining a curve class with generator multiples, and the candidate functional.
  let NW := oneCycleGroup C[X.over,I].blowUp ⧸
    (⨅ L : InvertibleSheaf C[X.over,I].blowUp, (oneCyclePairing Wmap L).ker)
  let Ψ : (NW × ℤ × ℤ) →+ (N₁[X.over] × (Fin 3 → ℤ)) :=
    { toFun := fun t => lat.1.2.1 t.1 + t.2.1 • (0, ![0, 0, 1]) + t.2.2 • (0, ![0, 1, -1]),
      map_zero' := by simp,
      map_add' := by
        intro a b
        simp only [map_add, add_zsmul, Prod.fst_add, Prod.snd_add]
        abel }
  have hΨ : ∀ t : NW × ℤ × ℤ, Ψ t =
      lat.1.2.1 t.1 + t.2.1 • (0, ![0, 0, 1]) + t.2.2 • (0, ![0, 1, -1]) := fun t => rfl
  let Φhom : (NW × ℤ × ℤ) →+ ℝ :=
    { toFun := fun t => ampleCurveEnergy Wmap ω t.1 +
        (t.2.1 : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) +
        (t.2.2 : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2),
      map_zero' := by simp,
      map_add' := by
        intro a b
        simp only [map_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring }
  have hΦhom : ∀ t : NW × ℤ × ℤ, Φhom t = ampleCurveEnergy Wmap ω t.1 +
      (t.2.1 : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) +
      (t.2.2 : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) := fun t => rfl
  have hcoordz2 : ∀ δ : NW, (lat.1.2.1 δ).2 2 = 0 := fun δ => rfl
  have hker : ∀ t : NW × ℤ × ℤ, Ψ t = 0 → Φhom t = 0 := by
    rintro ⟨δ, i, j⟩ ht
    rw [hΨ] at ht
    have ht2 := congrFun (congrArg Prod.snd ht) 2
    have ht1 := congrArg Prod.fst ht
    have ht20 := congrFun (congrArg Prod.snd ht) 0
    have ht21 := congrFun (congrArg Prod.snd ht) 1
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Prod.snd_zero, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, smul_zero, add_zero,
      zero_add] at ht1 ht20 ht21 ht2
    rw [hcoordz2 δ] at ht2
    simp at ht1 ht20 ht21 ht2
    have ht1' : (lat.1.2.1 δ).1 = 0 := ht1
    obtain ⟨hij, hδeq⟩ : i = j ∧ lat.1.2.1 δ = (-j) • (0, ![0, 1, 0]) := by
      refine ⟨by linarith [ht2, hcoordz2 δ], ?_⟩
      ext
      · simp only [Prod.smul_fst, smul_zero]
        exact ht1'
      · rename_i a
        fin_cases a
        · show (lat.1.2.1 δ).2 0 = -j * 0
          rw [mul_zero]
          exact ht20
        · show (lat.1.2.1 δ).2 1 = -j * 1
          rw [mul_one]
          linarith [ht21]
        · show (lat.1.2.1 δ).2 2 = -j * 0
          rw [mul_zero]
          exact hcoordz2 δ
    have hδ : δ = (-j) • δ₀ :=
      hcoord_inj (hδeq.trans (by rw [map_zsmul, hδ₀]))
    rw [hΦhom, hδ, map_zsmul]
    simp only [Prod.fst_smul, Prod.snd_smul, smul_eq_mul]
    have hcast : ((i : ℝ)) = (j : ℝ) := by exact_mod_cast hij
    rw [hcast]
    simp [zsmul_eq_mul]
    ring
  -- The induced functional on the range of `Ψ`, and its extension to all of `Λ`.
  have hex : ∀ l : Ψ.toIntLinearMap.range, ∃ t : NW × ℤ × ℤ, Ψ t = l.1 := by
    intro l
    obtain ⟨t, ht⟩ := l.2
    exact ⟨t, ht⟩
  choose τ hτ using hex
  have hΦwell : ∀ {t t' : NW × ℤ × ℤ}, Ψ t = Ψ t' → Φhom t = Φhom t' := by
    intro t t' h
    have h0 : Ψ (t - t') = 0 := by rw [map_sub, h, sub_self]
    have hw := hker (t - t') h0
    rwa [map_sub, sub_eq_zero] at hw
  let E' : Ψ.toIntLinearMap.range →+ ℝ :=
    { toFun := fun l => Φhom (τ l),
      map_zero' := by
        show Φhom (τ 0) = 0
        have h : Ψ (τ 0) = Ψ 0 := by rw [hτ 0]; simp
        rw [hΦwell h]; exact map_zero _
      map_add' := by
        intro a b
        show Φhom (τ (a + b)) = Φhom (τ a) + Φhom (τ b)
        have h : Ψ (τ (a + b)) = Ψ (τ a + τ b) := by
          rw [hτ (a + b), map_add, hτ a, hτ b]
          rfl
        rw [hΦwell h, map_add] }
  have hE'Ψ : ∀ t : NW × ℤ × ℤ, E' ⟨Ψ t, ⟨t, rfl⟩⟩ = Φhom t := fun t => hΦwell (hτ _)
  haveI : CategoryTheory.Injective (AddCommGrpCat.of ℝ) :=
    AddCommGrpCat.injective_of_divisible ℝ
  haveI : CategoryTheory.Mono
      (AddCommGrpCat.ofHom (Ψ.toIntLinearMap.range.subtype.toAddMonoidHom)) := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact Subtype.val_injective
  obtain ⟨hcat, hfac⟩ := CategoryTheory.Injective.factors
    (AddCommGrpCat.ofHom E')
    (AddCommGrpCat.ofHom (Ψ.toIntLinearMap.range.subtype.toAddMonoidHom))
  let e : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℝ := hcat.hom
  have heE' : ∀ l : Ψ.toIntLinearMap.range, e l.1 = E' l := by
    intro l
    exact CategoryTheory.ConcreteCategory.congr_hom hfac l
  have heΨ : ∀ t : NW × ℤ × ℤ, e (Ψ t) = Φhom t := fun t =>
    (heE' ⟨Ψ t, ⟨t, rfl⟩⟩).trans (hE'Ψ t)
  have he_decomp : ∀ (q0 : N₁[X.over] × (Fin 3 → ℤ)) (δq : NW), lat.1.2.1 δq = q0 →
      ∀ i j : ℕ, e (q0 + (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]))) =
        ampleCurveEnergy Wmap ω δq + ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
    intro q0 δq hδq i j
    have hΨeq : Ψ (δq, (i : ℤ), (j : ℤ)) =
        q0 + (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) := by
      rw [hΨ, hδq]
      simp [natCast_zsmul, add_assoc]
    rw [← hΨeq, heΨ, hΦhom]
    simp only [Int.cast_natCast]
    ring
  have hepos : ∀ l ∈ Ct, l ≠ 0 → 0 < e l := by
    intro l hl hl0
    obtain ⟨q0, hq0mem, i, j, hl_eq⟩ := hdecomp l hl
    obtain ⟨δq, hδqmem, hδqcoord⟩ := hq0mem
    have he_l : e l = ampleCurveEnergy Wmap ω δq +
        ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
      rw [hl_eq]
      exact he_decomp q0 δq hδqcoord i j
    have hhalf : (0 : ℝ) < ampleCurveEnergy Wmap ω δ₀ / 2 := by linarith [hε0]
    have hnonneg : (0 : ℝ) ≤ ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) :=
      mul_nonneg (by positivity) hhalf.le
    rcases eq_or_ne δq 0 with hδz | hδz
    · have hq00 : q0 = 0 := by
        rw [← hδqcoord, hδz]; simp
      have henergy : ampleCurveEnergy Wmap ω δq = 0 := by rw [hδz]; simp
      by_cases hij : i = 0 ∧ j = 0
      · exfalso
        apply hl0
        rw [hl_eq, hq00, hij.1, hij.2]; simp
      · have hposij : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by
          rcases Nat.eq_zero_or_pos i with hi | hi
          · have hj : j ≠ 0 := fun hj => hij ⟨hi, hj⟩
            have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
            linarith [Nat.cast_nonneg (α := ℝ) i]
          · have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
            linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [he_l, henergy]
        simp only [zero_add]
        exact mul_pos hposij hhalf
    · have henergy : 0 < ampleCurveEnergy Wmap ω δq :=
        hposfin.1 ⟨δq, hδqmem⟩ (fun h => hδz (congrArg Subtype.val h))
      rw [he_l]
      linarith
  have hhalf : (0 : ℝ) < ampleCurveEnergy Wmap ω δ₀ / 2 := by linarith [hε0]
  have hfin : ∀ t : ℝ, {l | l ∈ Ct ∧ e l < t}.Finite := by
    intro tB
    let N := ⌈tB / (ampleCurveEnergy Wmap ω δ₀ / 2)⌉₊
    have hF : ((fun p : (effectiveNumericalCurveClasses Wmap) × ℕ × ℕ =>
        lat.1.2.1 p.1.1 + p.2.1 • (0, ![0, 0, 1]) + p.2.2 • (0, ![0, 1, -1])) ''
        ({m | ampleCurveEnergy Wmap ω m.1 < tB} ×ˢ {i | i ≤ N} ×ˢ {j | j ≤ N})).Finite :=
      ((hposfin.2 tB).prod ((Set.finite_Iic N).prod (Set.finite_Iic N))).image _
    refine hF.subset ?_
    rintro l ⟨hlCt, hlt⟩
    obtain ⟨q0, hq0mem, i, j, hl_eq⟩ := hdecomp l hlCt
    obtain ⟨δq, hδqmem, hδqcoord⟩ := hq0mem
    have he_l : e l = ampleCurveEnergy Wmap ω δq +
        ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
      rw [hl_eq]
      exact he_decomp q0 δq hδqcoord i j
    have hterm : (0 : ℝ) ≤ ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) :=
      mul_nonneg (by positivity) hhalf.le
    have henergy_nonneg : (0 : ℝ) ≤ ampleCurveEnergy Wmap ω δq := by
      rcases eq_or_ne δq 0 with h0 | h0
      · rw [h0]; simp
      · exact (hposfin.1 ⟨δq, hδqmem⟩ (fun hh => h0 (congrArg Subtype.val hh))).le
    have henergy_lt : ampleCurveEnergy Wmap ω δq < tB := by linarith [he_l ▸ hlt]
    have hi_le : i ≤ N := by
      have hiR : (i : ℝ) ≤ tB / (ampleCurveEnergy Wmap ω δ₀ / 2) := by
        rw [le_div_iff₀ hhalf]
        have h1 : (i : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) ≤
            ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
          apply mul_le_mul_of_nonneg_right _ hhalf.le
          linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith [he_l ▸ hlt]
      exact_mod_cast le_trans hiR (Nat.le_ceil _)
    have hj_le : j ≤ N := by
      have hjR : (j : ℝ) ≤ tB / (ampleCurveEnergy Wmap ω δ₀ / 2) := by
        rw [le_div_iff₀ hhalf]
        have h1 : (j : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) ≤
            ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
          apply mul_le_mul_of_nonneg_right _ hhalf.le
          linarith [Nat.cast_nonneg (α := ℝ) i]
        linarith [he_l ▸ hlt]
      exact_mod_cast le_trans hjR (Nat.le_ceil _)
    refine ⟨(⟨δq, hδqmem⟩, i, j), ⟨henergy_lt, hi_le, hj_le⟩, ?_⟩
    show lat.1.2.1 δq + i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]) = l
    rw [hl_eq, show lat.1.2.1 δq = q0 from hδqcoord]
    abel
  have hCfin : ∀ l ∈ Ct, ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j →
      l - (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) ∉ Ct := by
    intro l hl
    obtain ⟨n, hn⟩ := exists_nat_gt (e l / (ampleCurveEnergy Wmap ω δ₀ / 2))
    refine ⟨n, fun i j hij hmem => ?_⟩
    have hd_nonneg : (0 : ℝ) ≤ e (l - (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]))) := by
      rcases eq_or_ne (l - (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]))) 0 with h0 | h0
      · rw [h0]; simp
      · exact (hepos _ hmem h0).le
    have he_d : e (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) =
        ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
      have h := he_decomp 0 0 (by simp) i j
      simpa using h
    have hel : e l = e (l - (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]))) +
        e (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) := by
      rw [← map_add, sub_add_cancel]
    have hn' : e l < (n : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
      have := (div_lt_iff₀ hhalf).mp hn
      linarith
    have hgeo : (n : ℝ) * (ampleCurveEnergy Wmap ω δ₀ / 2) ≤
        ((i : ℝ) + (j : ℝ)) * (ampleCurveEnergy Wmap ω δ₀ / 2) := by
      apply mul_le_mul_of_nonneg_right _ hhalf.le
      have hij' : (n : ℝ) ≤ (i : ℝ) + (j : ℝ) := by
        exact_mod_cast hij
      exact hij'
    rw [he_d] at hel
    linarith
  exact ⟨e, hepos, hfin, hCfin⟩

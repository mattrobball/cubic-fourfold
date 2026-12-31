module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55.comp_public.chartW55
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalProperties.Projective
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra




lemma chartW55_properties (r s : Fin 6) :
    let P5_std := (standardProjectiveO1 5).1
    let W55 := pullback P5_std.hom P5_std.hom
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    let cmpW55 : W55 ⟶ Prod :=
      pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    IsOpenImmersion (chartW55 r s) ∧
    (chartW55 r s).opensRange =
      (pullback.fst P5_std.hom P5_std.hom ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) ⊓
      (pullback.snd P5_std.hom P5_std.hom ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) ∧
    chartW55 r s ≫ pullback.fst P5_std.hom P5_std.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) r ∧
    chartW55 r s ≫ pullback.snd P5_std.hom P5_std.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) s ∧
    (∀ p : Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)),
      cmpW55 (chartW55 r s p) ∈ Set.range (pullback.diagonal toBaseP5) ↔
        ∀ a b : Fin 6, chartMinor r s a b ∈ p.asIdeal) := by
  intro P5_std W55 P5 toBaseP5 Prod cmp hcmp cmpW55
  obtain ⟨hOpen, hRange, hFst, hSnd⟩ := chartW55_basic r s
  refine ⟨hOpen, hRange, hFst, hSnd, fun p => ⟨chartW55_diag_mp r s p, ?_⟩⟩
  · intro hMin
    -- `chartMinor r s a b ∈ p.asIdeal` for all `a, b`. Pass to `K := FractionRing (R55 ⧸ p.asIdeal)`!
    let R55 := MvPolynomial (Fin 5 ⊕ Fin 5) ℂ
    let K := FractionRing (R55 ⧸ p.asIdeal)
    let φ : R55 →+* K := (algebraMap (R55 ⧸ p.asIdeal) K).comp (Ideal.Quotient.mk p.asIdeal)
    haveI : p.asIdeal.IsPrime := p.isPrime
    haveI : IsDomain (R55 ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
    have hAlgK : ∀ c : ℂ, φ (MvPolynomial.C c) = algebraMap ℂ K c := fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ (R55 ⧸ p.asIdeal) K c]
      rfl
    let uK : Fin 6 → K := fun k => φ (uCoord r k)
    let vK : Fin 6 → K := fun k => φ (vCoord s k)
    have huK : Ideal.span (Set.range uK) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨r, by simp [uK, uCoord, Fin.insertNth_apply_same]⟩) isUnit_one
    have hvK : Ideal.span (Set.range vK) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, by simp [vK, vCoord, Fin.insertNth_apply_same]⟩) isUnit_one
    have hMinK : ∀ a b : Fin 6, uK a * vK b = uK b * vK a := fun a b => by
      have h0 : φ (chartMinor r s a b) = 0 := by
        dsimp only [φ]
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hMin a b), map_zero]
      dsimp only [chartMinor] at h0
      rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
      exact h0
    have hScale : ∀ a : Fin 6, uK a = uK s * vK a := fun a => by
      have h := hMinK a s
      have hvs : vK s = 1 := by simp [vK, vCoord, Fin.insertNth_apply_same]
      rw [hvs, mul_one] at h; exact h
    have hus_ne : uK s ≠ 0 := by
      have h := hScale r
      have hur : uK r = 1 := by simp [uK, uCoord, Fin.insertNth_apply_same]
      rw [hur] at h
      exact fun h0 => one_ne_zero (by rw [h, h0, zero_mul])
    have hPtsEq : projectiveCoordinatePoint (R := ℂ) uK huK = projectiveCoordinatePoint (R := ℂ) vK hvK :=
      projectiveCoordinatePoint_eq_of_unit_rescaling uK vK huK hvK (Units.mk0 (uK s) hus_ne) hScale
    let q : Spec (.of K) ⟶ Spec (.of R55) := Spec.map (CommRingCat.ofHom φ)
    have hqPt : q ⟨⊥, Ideal.isPrime_bot⟩ = p := by
      apply PrimeSpectrum.ext
      ext x
      change φ x ∈ (⊥ : Ideal K) ↔ x ∈ p.asIdeal
      rw [Ideal.mem_bot]
      dsimp only [φ]
      rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R55 ⧸ p.asIdeal) K),
        Ideal.Quotient.eq_zero_iff_mem]
    have hqFst : q ≫ chartW55 r s ≫ cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 =
        projectiveCoordinatePoint (R := ℂ) uK huK := by
      have hChartR := (chart_comp_properties r).2.2
      have hStep : q ≫ chartW55 r s ≫ cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 =
          Spec.map (CommRingCat.ofHom (φ.comp (MvPolynomial.rename Sum.inl).toRingHom)) ≫
            projectiveCoordinatePoint (R := ℂ) (Fin.insertNth r 1 MvPolynomial.X)
              (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨r, by simp [Fin.insertNth_apply_same]⟩) isUnit_one) := by
        have h1 : chartW55 r s ≫ cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 =
            Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) ≫
              (ProjectiveSpace.chart (n := 5) (R := ℂ) r ≫ cmp.hom) := by
          rw [pullback.lift_fst, ← Category.assoc, hFst]
          erw [Category.assoc]
        rw [h1, hChartR, ← Category.assoc]
        dsimp only [q]
        rw [← Spec.map_comp]; rfl
      rw [hStep]
      exact projectiveCoordinatePoint_naturality (φ.comp (MvPolynomial.rename Sum.inl).toRingHom)
        (fun c => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
          exact hAlgK c)
        (Fin.insertNth r 1 MvPolynomial.X) _ uK huK
        (fun k => by
          dsimp only [uK, uCoord, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 1
          obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
          · simp [Fin.insertNth_apply_same]
          · simp [Fin.insertNth_apply_succAbove])
    have hqSnd : q ≫ chartW55 r s ≫ cmpW55 ≫ pullback.snd toBaseP5 toBaseP5 =
        projectiveCoordinatePoint (R := ℂ) vK hvK := by
      have hChartS := (chart_comp_properties s).2.2
      have hStep : q ≫ chartW55 r s ≫ cmpW55 ≫ pullback.snd toBaseP5 toBaseP5 =
          Spec.map (CommRingCat.ofHom (φ.comp (MvPolynomial.rename Sum.inr).toRingHom)) ≫
            projectiveCoordinatePoint (R := ℂ) (Fin.insertNth s 1 MvPolynomial.X)
              (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, by simp [Fin.insertNth_apply_same]⟩) isUnit_one) := by
        have h1 : chartW55 r s ≫ cmpW55 ≫ pullback.snd toBaseP5 toBaseP5 =
            Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫
              (ProjectiveSpace.chart (n := 5) (R := ℂ) s ≫ cmp.hom) := by
          rw [pullback.lift_snd, ← Category.assoc, hSnd]
          erw [Category.assoc]
        rw [h1, hChartS, ← Category.assoc]
        dsimp only [q]
        rw [← Spec.map_comp]; rfl
      rw [hStep]
      exact projectiveCoordinatePoint_naturality (φ.comp (MvPolynomial.rename Sum.inr).toRingHom)
        (fun c => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
          exact hAlgK c)
        (Fin.insertNth s 1 MvPolynomial.X) _ vK hvK
        (fun k => by
          dsimp only [vK, vCoord, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 1
          obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
          · simp [Fin.insertNth_apply_same]
          · simp [Fin.insertNth_apply_succAbove])
    have hqDiag : q ≫ chartW55 r s ≫ cmpW55 =
        projectiveCoordinatePoint (R := ℂ) vK hvK ≫ pullback.diagonal toBaseP5 := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hqFst, hPtsEq, Category.assoc,
          pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, hqSnd, Category.assoc,
          pullback.diagonal_snd, Category.comp_id]
    refine ⟨projectiveCoordinatePoint (R := ℂ) vK hvK ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    have hqApp := congrArg (fun g : Spec (.of K) ⟶ Prod => g ⟨⊥, Ideal.isPrime_bot⟩) hqDiag
    change (q ≫ chartW55 r s ≫ cmpW55) ⟨⊥, Ideal.isPrime_bot⟩ =
      (projectiveCoordinatePoint (R := ℂ) vK hvK ≫ pullback.diagonal toBaseP5) ⟨⊥, Ideal.isPrime_bot⟩ at hqApp
    dsimp only [R55] at hqPt
    erw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hqPt] at hqApp
    exact hqApp.symm

end HodgeAtoms.IncidenceChowClass

end

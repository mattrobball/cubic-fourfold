module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- The normalized homogeneous coordinates on the `s`-th standard affine chart of `ℙ^a`:
the `s`-th entry is `1`, the other entries are the chart variables. -/
abbrev chartCoord (a : ℕ) (s : Fin (a + 1)) : Fin (a + 1) → chartRing a s :=
  fun i => if h : i = s then 1 else MvPolynomial.X ⟨i, h⟩

theorem chartCoord_self (a : ℕ) (s : Fin (a + 1)) : chartCoord a s s = 1 := by
  simp [chartCoord]

theorem chartCoord_span (a : ℕ) (s : Fin (a + 1)) :
    Ideal.span (Set.range (chartCoord a s)) = ⊤ := by
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, chartCoord_self a s⟩) isUnit_one

/-- The `s`-th standard chart of `ℙ^a`, composed with the comparison to the complex projective
space over `Spec ℂ`, is the projective coordinate point of the normalized chart coordinates. -/
theorem chartProjO1_comp_comparison (a : ℕ) (s : Fin (a + 1)) :
    chartProjO1 a s ≫ (standardProjectiveComparison a).hom =
      projectiveCoordinatePoint (R := ℂ) (chartCoord a s) (chartCoord_span a s) := by
  let R₀ := ULift.{0, 0} ℤ
  let 𝒜 := homogeneousSubmodule (Fin (a + 1)) R₀
  let ℬ := homogeneousSubmodule (Fin (a + 1)) ℂ
  let B := chartRing a s
  let φ : MvPolynomial (Fin (a + 1)) ℂ →+* B :=
    (Proj.dehomogenize ℂ s).toRingHom
  let ev : MvPolynomial (Fin (a + 1)) R₀ →+* B :=
    MvPolynomial.eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) (chartCoord a s)
  have hφunit : IsUnit (φ (MvPolynomial.X s)) := by
    rw [show φ (MvPolynomial.X s) = 1 by
      simp [φ, Proj.dehomogenize_X_self]]
    exact isUnit_one
  have hevXs : ev (MvPolynomial.X s) = 1 := by
    simp [ev, chartCoord]
  have hevunit : IsUnit (ev (MvPolynomial.X s)) := by
    rw [hevXs]
    exact isUnit_one
  have hdehom_symm : ∀ (g : MvPolynomial (Fin (a + 1)) ℂ) (hg : g = MvPolynomial.X s),
      (Proj.dehom ℂ s g hg).symm.toRingHom =
        Away.lift ℬ φ (by rw [hg]; exact hφunit) := by
    intro g hg
    apply RingHom.ext
    intro z
    obtain ⟨n, p, hp, rfl⟩ :=
      Away.mk_surjective ℬ (hg ▸ Proj.X_mem_one ℂ s) z
    have hp_mem : p ∈ homogeneousSubmodule (Fin (a + 1)) ℂ n := by simpa [ℬ] using hp
    have hdehom_p : Proj.dehom ℂ s g hg (Proj.dehomogenize ℂ s p) =
        Away.mk ℬ (hg ▸ Proj.X_mem_one ℂ s) n p hp := by
      rw [Proj.dehom_apply, Proj.dehomAux_dehomogenize,
        Proj.aeval_mkX_of_mem ℂ s g hg hp_mem]
    have hsymm_apply : (Proj.dehom ℂ s g hg).symm
        (Away.mk ℬ (hg ▸ Proj.X_mem_one ℂ s) n p hp) = Proj.dehomogenize ℂ s p := by
      calc
        (Proj.dehom ℂ s g hg).symm (Away.mk ℬ (hg ▸ Proj.X_mem_one ℂ s) n p hp)
            = (Proj.dehom ℂ s g hg).symm (Proj.dehom ℂ s g hg (Proj.dehomogenize ℂ s p)) := by
              rw [hdehom_p]
        _ = Proj.dehomogenize ℂ s p := (Proj.dehom ℂ s g hg).symm_apply_apply _
    have hunit : (by rw [hg]; exact hφunit : IsUnit (φ g)).unit = 1 := by
      apply Units.ext
      rw [IsUnit.unit_spec]
      rw [hg]
      simp [φ, Proj.dehomogenize_X_self]
    calc
      (Proj.dehom ℂ s g hg).symm.toRingHom
          (Away.mk ℬ (hg ▸ Proj.X_mem_one ℂ s) n p hp)
          = Proj.dehomogenize ℂ s p := hsymm_apply
      _ = φ p := rfl
      _ = Away.lift ℬ φ (by rw [hg]; exact hφunit)
            (Away.mk ℬ (hg ▸ Proj.X_mem_one ℂ s) n p hp) := by
            rw [Away.lift_mk, hunit]
            simp
  have hcomp_ring : φ.comp (Proj.gradedMap R₀ ℂ).toRingHom = ev := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hgraded : (Proj.gradedMap R₀ ℂ) (MvPolynomial.C c) =
          (MvPolynomial.C (algebraMap R₀ ℂ c) : MvPolynomial (Fin (a + 1)) ℂ) := by
        rw [Proj.gradedMap_apply, MvPolynomial.map_C]
      change (Proj.dehomogenize ℂ s) ((Proj.gradedMap R₀ ℂ) (MvPolynomial.C c)) =
        ev (MvPolynomial.C c)
      rw [hgraded]
      have hdehC : (Proj.dehomogenize ℂ s)
          (MvPolynomial.C (algebraMap R₀ ℂ c) : MvPolynomial (Fin (a + 1)) ℂ) =
          (MvPolynomial.C (algebraMap R₀ ℂ c) : MvPolynomial {i : Fin (a + 1) // i ≠ s} ℂ) := by
        change (Proj.dehomogenize ℂ s)
            (algebraMap ℂ (MvPolynomial (Fin (a + 1)) ℂ) (algebraMap R₀ ℂ c)) =
          algebraMap ℂ (MvPolynomial {i : Fin (a + 1) // i ≠ s} ℂ) (algebraMap R₀ ℂ c)
        exact (Proj.dehomogenize ℂ s).commutes (algebraMap R₀ ℂ c)
      rw [hdehC]
      change (MvPolynomial.C ((algebraMap R₀ ℂ) c) : MvPolynomial {i : Fin (a + 1) // i ≠ s} ℂ) =
        (MvPolynomial.eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)
          (chartCoord a s)) (MvPolynomial.C c)
      rw [MvPolynomial.eval₂Hom_C]
      have hval : (algebraMap R₀ ℂ) c = (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom c) := rfl
      rw [hval]
      simp [Int.castRingHom, map_intCast]
    · intro i
      change (Proj.dehomogenize ℂ s) ((Proj.gradedMap R₀ ℂ) (MvPolynomial.X i)) =
        ev (MvPolynomial.X i)
      rw [show (Proj.gradedMap R₀ ℂ) (MvPolynomial.X i) =
          (MvPolynomial.X i : MvPolynomial (Fin (a + 1)) ℂ) from Proj.gradedMap_X R₀ ℂ i]
      change (Proj.dehomogenize ℂ s) (MvPolynomial.X i) =
        (MvPolynomial.eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)
          (chartCoord a s)) (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X']
      by_cases h : i = s
      · subst h
        simp [Proj.dehomogenize_X_self, chartCoord]
      · simp [Proj.dehomogenize_X_of_ne ℂ s h, chartCoord, h]
  have hcmp : (standardProjectiveComparison a).hom ≫
      ProjectiveSpace.toBase (Fin (a + 1)) (Spec (CommRingCat.of ℂ)) =
      (standardProjectiveO1 a).1.hom := by
    rw [← standardProjectiveComparison_inv_toBase a, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  apply pullback.hom_ext
  · change (chartProjO1 a s ≫ (standardProjectiveComparison a).hom) ≫
        ProjectiveSpace.toBase (Fin (a + 1)) (Spec (CommRingCat.of ℂ)) =
      (projectiveCoordinatePoint (R := ℂ) (chartCoord a s) (chartCoord_span a s)) ≫
        ProjectiveSpace.toBase (Fin (a + 1)) (Spec (CommRingCat.of ℂ))
    rw [Category.assoc, hcmp, chartProjO1_toSpec, projectiveCoordinatePoint_toBase]
  · obtain ⟨hf, hp⟩ :=
      projectiveCoordinatePoint_snd (R := ℂ) (chartCoord a s) (chartCoord_span a s)
    change (chartProjO1 a s ≫ (standardProjectiveComparison a).hom) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin (a + 1)) (ULift.{0, 0} ℤ)))) =
      (projectiveCoordinatePoint (R := ℂ) (chartCoord a s) (chartCoord_span a s)) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin (a + 1)) (ULift.{0, 0} ℤ))))
    rw [hp]
    rw [show (chartProjO1 a s ≫ (standardProjectiveComparison a).hom) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin (a + 1)) (ULift.{0, 0} ℤ)))) =
        chartProjO1 a s ≫ ((standardProjectiveComparison a).hom ≫
          pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj (homogeneousSubmodule (Fin (a + 1)) (ULift.{0, 0} ℤ)))))
      from Category.assoc _ _ _]
    rw [standardProjectiveComparison_hom_snd]
    have hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map ev = ⊤ := by
      refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
      have hX : (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) R₀) ∈ 𝒜 1 :=
        Proj.X_mem_one R₀ s
      have hmem : (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) R₀) ∈
          (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one hX
      have := Ideal.mem_map_of_mem ev hmem
      simpa [hevXs] using this
    have hfrom := AlgebraicGeometry.Proj.fromOfGlobalSections_Spec_eq_awayLift
      (𝒜 := 𝒜) (B := B) ev hirr one_pos (Proj.X_mem_one R₀ s) hevunit
    rw [show (Proj.fromOfGlobalSections 𝒜
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ev)
          (by rw [← Ideal.map_map, hirr, Ideal.map_top]) :
        Spec (CommRingCat.of B) ⟶ Proj 𝒜) =
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hevunit)) ≫
          Proj.awayι 𝒜 (MvPolynomial.X s) (Proj.X_mem_one R₀ s) one_pos from hfrom]
    have hgradedX : (Proj.gradedMap R₀ ℂ) (MvPolynomial.X s) =
        (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) ℂ) :=
      Proj.gradedMap_X R₀ ℂ s
    have hchart := chartProjO1_comp_projMap a s
    have hring := hdehom_symm ((Proj.gradedMap R₀ ℂ) (MvPolynomial.X s)) hgradedX
    have hcomp_eq : ((Proj.dehom ℂ s ((Proj.gradedMap R₀ ℂ) (MvPolynomial.X s)) hgradedX).symm.toRingHom.comp
        (Away.map (Proj.gradedMap R₀ ℂ)
          (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) R₀))) =
        Away.lift 𝒜 ev hevunit := by
      rw [hring]
      have hFunit : IsUnit (φ ((Proj.gradedMap R₀ ℂ) (MvPolynomial.X s))) := by
        rw [hgradedX]
        exact hφunit
      have step := Away.lift_comp_map φ (Proj.gradedMap R₀ ℂ)
        (s := (MvPolynomial.X s : MvPolynomial (Fin (a + 1)) R₀)) hFunit
      erw [step]
      apply (Away.lift_eq_iff_exists_unit (φ.comp (Proj.gradedMap R₀ ℂ).toRingHom) ev
        (Proj.X_mem_one R₀ s) _ hevunit).mpr
      refine ⟨1, fun n p hp => ?_⟩
      have hEq : (φ.comp (Proj.gradedMap R₀ ℂ).toRingHom) p = ev p :=
        RingHom.congr_fun hcomp_ring p
      rw [hEq]
      simp
    rw [hchart, hcomp_eq]

end

end HodgeAtoms

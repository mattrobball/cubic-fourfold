module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.RingTheory.Smooth.Hypersurface
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties

public section

open MvPolynomial CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Partial derivatives commute with setting one variable to `1` and renaming the others. -/
theorem pderiv_aeval_dehomogenize {σ τ R : Type*} [CommRing R] [DecidableEq σ] (j : σ)
    (e : τ ≃ {k : σ // k ≠ j}) (l : τ) (p : MvPolynomial σ R) :
    pderiv l (aeval (fun k : σ => if hk : k = j then (1 : MvPolynomial τ R)
        else X (e.symm ⟨k, hk⟩)) p) =
      aeval (fun k : σ => if hk : k = j then (1 : MvPolynomial τ R) else X (e.symm ⟨k, hk⟩))
        (pderiv (e l : σ) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have hX : pderiv l (if hk : k = j then (1 : MvPolynomial τ R) else X (e.symm ⟨k, hk⟩)) =
        aeval (fun k : σ => if hk : k = j then (1 : MvPolynomial τ R) else X (e.symm ⟨k, hk⟩))
          (pderiv (e l : σ) (X k : MvPolynomial σ R)) := by
      by_cases hk : k = j
      · rw [dite_eq_left hk, pderiv_one, pderiv_X_of_ne, map_zero]
        rw [hk]
        exact (e l).2.symm
      · rw [dite_eq_right hk]
        by_cases hkl : k = (e l : σ)
        · have hl : e.symm ⟨k, hk⟩ = l := by
            rw [e.symm_apply_eq]
            exact Subtype.ext hkl
          rw [hl, pderiv_X_self, hkl, pderiv_X_self, map_one]
        · have hl : e.symm ⟨k, hk⟩ ≠ l := by
            intro h
            rw [e.symm_apply_eq] at h
            exact hkl (congrArg Subtype.val h)
          rw [pderiv_X_of_ne hl, pderiv_X_of_ne hkl, map_zero]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, aeval_X, hX]

/-- A nonzero homogeneous cubic whose gradient vanishes only at the origin defines a smooth
hypersurface. -/
theorem smooth_cubicHypersurface_of_gradient (G : MvPolynomial (Fin 6) ℂ) (hG0 : G ≠ 0)
    (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hgrad : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i G) ≠ 0) :
    Smooth («def.parameter_space_of_cubics.cubic_hypersurface» G hG0 hG).1.hom := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {G}) := by
    apply Ideal.homogeneous_span 𝒜 {G}
    intro x hx
    rcases hx with rfl
    exact ⟨3, hG⟩
  have hchart (j : Fin 6) := «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion»
    G hG0 hG j (finSuccAboveEquiv j)
  dsimp only at hchart
  choose ι hι hcomp hrange using hchart
  have htop : ⨆ j, (ι j).opensRange = ⊤ := by
    rw [iSup_congr hrange]
    exact HomogeneousIdeal.iSup_basicOpen_eq_top
      (⟨Ideal.span {G}, hI⟩ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
  have hsmooth (j : Fin 6) : Algebra.Smooth ℂ (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span
      {MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
          else MvPolynomial.X ((finSuccAboveEquiv j).symm ⟨k, hk⟩)) G}) := by
    set e := finSuccAboveEquiv j with he
    set g : Fin 6 → MvPolynomial (Fin 5) ℂ := fun k =>
      if hk : k = j then 1 else X (e.symm ⟨k, hk⟩) with hg
    set f : MvPolynomial (Fin 5) ℂ := MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
      (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
        else MvPolynomial.X (e.symm ⟨k, hk⟩)) G with hf
    have hfg : f = aeval g G := by
      rw [hf]
      change aeval (fun k : Fin 6 => if hk : k = j then (MvPolynomial.C 1 : MvPolynomial (Fin 5) ℂ)
        else MvPolynomial.X (e.symm ⟨k, hk⟩)) G = aeval g G
      simp only [map_one, hg]
    have hcrit : ∀ Q : Ideal (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}), Q.IsPrime →
        ∃ l : Fin 5, Ideal.Quotient.mk (Ideal.span {f}) (pderiv l f) ∉ Q := by
      intro Q hQ
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      let J : Ideal (MvPolynomial (Fin 5) ℂ) :=
        Ideal.span (insert f (Set.range fun l => pderiv l f))
      have hJQ : J ≤ Q.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
        rw [Ideal.span_le]
        rintro p (rfl | ⟨l, rfl⟩)
        · rw [SetLike.mem_coe, Ideal.mem_comap,
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
          exact Q.zero_mem
        · exact hcon l
      have hJ : J ≠ ⊤ := fun h => by
        have htopQ : Q.comap (Ideal.Quotient.mk (Ideal.span {f})) = ⊤ := top_le_iff.1 (h ▸ hJQ)
        have h1 : (1 : MvPolynomial (Fin 5) ℂ) ∈
            Q.comap (Ideal.Quotient.mk (Ideal.span {f})) := htopQ ▸ Submodule.mem_top
        rw [Ideal.mem_comap, map_one] at h1
        exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
      have hZ : (MvPolynomial.zeroLocus ℂ J).Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]
        intro h
        have h2 := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J
        rw [h, MvPolynomial.vanishingIdeal_empty] at h2
        exact hJ (Ideal.radical_eq_top.1 h2.symm)
      obtain ⟨a, ha⟩ := hZ
      have hfa : eval a f = 0 := by
        have h := ha f (Ideal.subset_span (Set.mem_insert _ _))
        rwa [aeval_eq_eval] at h
      have hda (l : Fin 5) : eval a (pderiv l f) = 0 := by
        have h := ha (pderiv l f) (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨l, rfl⟩))
        rwa [aeval_eq_eval] at h
      set v : Fin 6 → ℂ := fun k => if hk : k = j then 1 else a (e.symm ⟨k, hk⟩) with hv
      have hcompose (q : MvPolynomial (Fin 6) ℂ) : eval a (aeval g q) = eval v q := by
        have h : (aeval a).comp (aeval g) =
            (aeval v : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] ℂ) := by
          refine MvPolynomial.algHom_ext fun k => ?_
          rw [AlgHom.comp_apply, aeval_X, aeval_X]
          by_cases hk : k = j
          · simp [hg, hv, hk]
          · simp [hg, hv, hk]
        have h' := DFunLike.congr_fun h q
        rwa [AlgHom.comp_apply, aeval_eq_eval, aeval_eq_eval] at h'
      have hvj : v j = 1 := by simp [hv]
      have hv0 : v ≠ 0 := fun h => by
        have := congrFun h j
        rw [hvj] at this
        exact one_ne_zero this
      have hGv : eval v G = 0 := by rw [← hcompose, ← hfg, hfa]
      have hother (i : Fin 6) (hi : i ≠ j) : eval v (pderiv i G) = 0 := by
        have h := hda (e.symm ⟨i, hi⟩)
        rw [hfg, hg, pderiv_aeval_dehomogenize j e, ← hg, hcompose, e.apply_symm_apply] at h
        exact h
      have hj : eval v (pderiv j G) = 0 := by
        have hE := congrArg (eval v)
          (IsHomogeneous.sum_X_mul_pderiv ((mem_homogeneousSubmodule _ _).1 hG))
        rw [map_sum, map_nsmul, hGv, smul_zero, Finset.sum_eq_single j] at hE
        · rwa [map_mul, eval_X, hvj, one_mul] at hE
        · intro i _ hi
          rw [map_mul, hother i hi, mul_zero]
        · simp
      obtain ⟨i, hi⟩ := hgrad v hv0
      by_cases hij : i = j
      · exact hi (hij ▸ hj)
      · exact hi (hother i hij)
    have : Algebra.FinitePresentation ℂ (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) :=
      Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f)
    refine ⟨?_, this⟩
    rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
    intro Q
    obtain ⟨l, hl⟩ := hcrit Q.asIdeal Q.isPrime
    have := (MvPolynomial.isStandardSmoothOfRelativeDimension_localizationAway_pderiv
      (R := ℂ) f l).isStandardSmooth
    exact (Algebra.basicOpen_subset_smoothLocus_iff
      (f := Ideal.Quotient.mk (Ideal.span {f}) (pderiv l f))).2 inferInstance hl
  let 𝒰 := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 6) _ ι (fun x => by
    have hx : x ∈ ⨆ j, (ι j).opensRange := htop ▸ trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨j, hj⟩) hι
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun j => ?_
  change Smooth (ι j ≫ _)
  rw [hcomp j]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 (hsmooth j))

/-- **A cubic with nonvanishing gradient is the equation of a smooth cubic fourfold.** -/
@[blueprint "nl_equation_of_gradient"]
theorem exists_equation_of_gradient (G : MvPolynomial (Fin 6) ℂ)
    (hG : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hgrad : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i G) ≠ 0) :
    ∃ E : SmoothCubicEquation, E.form = G := by
  have hG0 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hgrad (Pi.single 0 1) (Pi.single_ne_zero_iff.2 one_ne_zero)
    exact hi (by simp)
  exact ⟨⟨G, hG0, hG, (cubicHypersurface_smooth_iff G hG0 hG).2
    (smooth_cubicHypersurface_of_gradient G hG0 hG hgrad)⟩, rfl⟩

/-- There is a smooth cubic fourfold with the Fermat equation. -/
theorem exists_fermatEquation :
    ∃ F : SmoothCubicEquation, F.form = ∑ i : Fin 6, (X i : MvPolynomial (Fin 6) ℂ) ^ 3 :=
  exists_equation_of_gradient _ ((mem_homogeneousSubmodule _ _).2 fermatCubic_isHomogeneous)
    fun _ hx => exists_pderiv_fermatCubic_ne hx

end HodgeAtoms

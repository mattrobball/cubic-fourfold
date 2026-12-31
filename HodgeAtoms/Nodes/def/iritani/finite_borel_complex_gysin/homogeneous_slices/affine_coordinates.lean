module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- Both coordinate maps of the affine space on the complex points of affine space are
holomorphic: they are the values of global sections. -/
theorem affineSpaceHomeomorph_contMDiff (s : ℕ) :
    letI : SmoothOfRelativeDimension s
        (Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ Spec (CommRingCat.of ℂ))).hom :=
      AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_of_card_eq
        (Spec (CommRingCat.of ℂ)) (Nat.card_fin s)
    ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
      (AlgebraicGeometry.ComplexPoint.affineSpaceHomeomorph (Fin s)) := by
  letI : SmoothOfRelativeDimension s
      (Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ Spec (CommRingCat.of ℂ))).hom :=
    AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_of_card_eq
      (Spec (CommRingCat.of ℂ)) (Nat.card_fin s)
  let X := Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ Spec (CommRingCat.of ℂ))
  rw [contMDiff_pi_module_iff]
  intro i
  have heq : (fun z : ComplexPoint X ↦
        AlgebraicGeometry.ComplexPoint.affineSpaceHomeomorph (Fin s) z i) =
      fun z : ComplexPoint X ↦
        Point.evaluate ⊤ (AffineSpace.coord (Spec (CommRingCat.of ℂ)) i) z := by
    funext z
    show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (z.left.appTop (AffineSpace.coord (Spec (CommRingCat.of ℂ)) i)) = _
    exact (ComplexPoint.evaluate_top_eq_appTop _ _).symm
  rw [heq]
  have h := HodgeAtoms.contMDiffOn_evaluate (U := X) (n := s) ⊤
    (AffineSpace.coord (Spec (CommRingCat.of ℂ)) i)
  rw [show (Point.overOpen (⊤ : X.left.Opens) : Set (ComplexPoint X)) = Set.univ by
    ext z
    simp [Point.overOpen]] at h
  rw [contMDiffOn_univ] at h
  exact h

set_option linter.style.haveILetI false in
/-- The inverse of the affine-space homeomorphism is holomorphic: in a local algebraic
chart a coordinate is a quotient of evaluations of global sections, and each evaluation is
holomorphic because it is the value of a polynomial at the parameter. -/
theorem affineSpaceHomeomorph_symm_contMDiff (s : ℕ) :
    letI : SmoothOfRelativeDimension s
        (Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ Spec (CommRingCat.of ℂ))).hom :=
      AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_of_card_eq
        (Spec (CommRingCat.of ℂ)) (Nat.card_fin s)
    ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
      (AlgebraicGeometry.ComplexPoint.affineSpaceHomeomorph (Fin s)).symm := by
  letI : SmoothOfRelativeDimension s
      (Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ Spec (CommRingCat.of ℂ))).hom :=
    AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_of_card_eq
      (Spec (CommRingCat.of ℂ)) (Nat.card_fin s)
  let X := Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ Spec (CommRingCat.of ℂ))
  intro v0
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · exact (ComplexPoint.continuous_affineSpaceEquiv_symm (Fin s)).continuousAt
  · rw [extChartAt_model_space_eq_id]
    simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq,
      modelWithCornersSelf_coe, Set.range_id]
    rw [contDiffWithinAt_pi]
    intro i
    have hΨ : (⇑(AlgebraicGeometry.ComplexPoint.affineSpaceHomeomorph (Fin s)).symm :
        (Fin s → ℂ) → ComplexPoint X) =
      (⇑(ComplexPoint.affineSpaceEquiv (Fin s)).symm : (Fin s → ℂ) → ComplexPoint X) :=
      funext fun v ↦ rfl
    simp only [hΨ]
    set z0 : ComplexPoint X := (ComplexPoint.affineSpaceEquiv (Fin s)).symm v0 with hz0
    let D := ComplexPoint.localEtaleCoordinates X s z0
    let U : X.left.Opens := D.ambientCoordinateOpen
    let sec := D.ambientCoordinateSection i
    have hU0 : z0 ∈ Point.overOpen U := by
      have hmem := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source
        X s z0 z0 (ComplexPoint.mem_localChart_source X s z0)
      simpa only [D, U, LocalEtaleCoordinates.ambientCoordinateOpen,
        Scheme.Opens.ι_image_top] using hmem
    have hAff : IsAffine X.left := inferInstanceAs (IsAffine (ComplexPoint.complexAffineSpace (Fin s)))
    have hU0' : z0.underlying ∈ U := hU0
    obtain ⟨g, hg_le, hg_mem⟩ :=
      (isAffineOpen_top X.left).exists_basicOpen_le ⟨z0.underlying, hU0'⟩ trivial
    let σg := X.left.presheaf.map (homOfLE hg_le).op sec
    obtain ⟨k, a, hdiv⟩ :=
      ComplexPoint.exists_evaluate_affine_basicOpen_eq_div (X := X) g σg
    have hnum : ContDiffWithinAt ℂ ω
        (fun v : Fin s → ℂ ↦
          MvPolynomial.eval v (ComplexPoint.affineGlobalPolynomial a)) Set.univ v0 :=
      ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Fin s → ℂ))
        (ComplexPoint.affineGlobalPolynomial a)) v0 (Set.mem_univ v0)).contDiffAt.contDiffWithinAt
    have hden : ContDiffWithinAt ℂ ω
        (fun v : Fin s → ℂ ↦
          MvPolynomial.eval v (ComplexPoint.affineGlobalPolynomial g)) Set.univ v0 :=
      ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Fin s → ℂ))
        (ComplexPoint.affineGlobalPolynomial g)) v0 (Set.mem_univ v0)).contDiffAt.contDiffWithinAt
    have hden0 : MvPolynomial.eval v0 (ComplexPoint.affineGlobalPolynomial g) ≠ 0 := by
      have htop : z0 ∈ Point.overOpen (⊤ : X.left.Opens) := by simp [Point.overOpen]
      have hin : z0 ∈ Point.overOpen (X.left.basicOpen g) := by
        have hg_pt : Point.underlying z0 ∈ X.left.basicOpen g := by simpa using hg_mem
        rw [Point.overOpen, Set.mem_ofPred_eq]
        exact hg_pt
      have hne : Point.evaluate ⊤ g z0 ≠ 0 :=
        (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g z0 htop).mp hin
      rwa [ComplexPoint.evaluate_affineSpaceEquiv_symm_top] at hne
    have hq : ContDiffWithinAt ℂ ω
        (fun v : Fin s → ℂ ↦ MvPolynomial.eval v (ComplexPoint.affineGlobalPolynomial a) /
          MvPolynomial.eval v (ComplexPoint.affineGlobalPolynomial g) ^ k)
        Set.univ v0 :=
      hnum.div (hden.pow k) (pow_ne_zero k hden0)
    have hden_ev : ∀ᶠ v in nhdsWithin v0 Set.univ,
        MvPolynomial.eval v (ComplexPoint.affineGlobalPolynomial g) ≠ 0 := by
      have hc : ContinuousAt
          (fun v : Fin s → ℂ ↦
            MvPolynomial.eval v (ComplexPoint.affineGlobalPolynomial g)) v0 :=
        ContDiffAt.continuousAt hden
      rw [nhdsWithin_univ]
      exact hc.eventually (isOpen_compl_singleton.mem_nhds hden0)
    have hbasic : ∀ᶠ v in nhdsWithin v0 Set.univ,
        ((ComplexPoint.affineSpaceEquiv (Fin s)).symm v) ∈
          Point.overOpen (X.left.basicOpen g) := by
      filter_upwards [hden_ev] with v hv
      have htop : (ComplexPoint.affineSpaceEquiv (Fin s)).symm v ∈
          Point.overOpen (⊤ : X.left.Opens) := by simp [Point.overOpen]
      rw [Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g _ htop]
      rwa [ComplexPoint.evaluate_affineSpaceEquiv_symm_top]
    have hsrc : ∀ᶠ v in nhdsWithin v0 Set.univ,
        ((ComplexPoint.affineSpaceEquiv (Fin s)).symm v) ∈
          (ComplexPoint.localChart X s z0).source := by
      rw [nhdsWithin_univ]
      have hcont : ContinuousAt
          (fun v : Fin s → ℂ ↦ (ComplexPoint.affineSpaceEquiv (Fin s)).symm v) v0 :=
        (ComplexPoint.continuous_affineSpaceEquiv_symm (Fin s)).continuousAt
      exact hcont.eventually
        ((ComplexPoint.localChart X s z0).open_source.mem_nhds
          (ComplexPoint.mem_localChart_source X s z0))
    refine hq.congr_of_eventuallyEq_of_mem ?_ trivial
    filter_upwards [hsrc, hbasic] with v hvS hvB
    have hchart : chartAt (Fin s → ℂ) z0 = ComplexPoint.localChart X s z0 := rfl
    simp only [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq]
    rw [hchart]
    rw [ComplexPoint.localChart_apply_component_eq_evaluate X s z0 _ hvS i]
    rw [Point.evaluate_res hg_le sec _ hvB]
    rw [hdiv _ hvB]
    rw [ComplexPoint.evaluate_affineSpaceEquiv_symm_top,
      ComplexPoint.evaluate_affineSpaceEquiv_symm_top]

end HodgeAtoms

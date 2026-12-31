module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition
import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The forward lift in one standard chart, before removing the choice of representative. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.forward_lift.standard_chart_lift"]
lemma homogeneousCoordinateStandardChartLift
    {n d : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d)
    (v : ComplexProjectiveSpace.CoordinateSpace n) (hv : v ≠ 0)
    (hzero : MvPolynomial.eval v F = 0) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    let H := scheme_hypersurface_subscheme (MvPolynomial (Fin (n + 1)) ℂ) 𝒜 F d hhom
    let a : ULift.{0, 0} ℤ →+* ℂ :=
      (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
    ∃ (q : ComplexPoint (Over.mk (H.ι ≫ Proj.toSpecCoeff 𝒜))),
      q.left ≫ H.ι ≫
      @Proj.projMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ a.toAlgebra =
        ComplexProjectiveSpace.chartIntegralProj (n := n) v hv := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun j => by simpa using h j)
  dsimp only
  -- abbreviations matching the statement
  set 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ with h𝒜
  set H := scheme_hypersurface_subscheme (MvPolynomial (Fin (n + 1)) ℂ) 𝒜 F d hhom with hH
  set a : ULift.{0, 0} ℤ →+* ℂ :=
    (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom with ha
  -- the hypersurface ideal and quotient grading
  let I := schemeHypersurfaceIdeal 𝒜 F d hhom
  letI : GradedAlgebra I.quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I.toIdeal I.isHomogeneous
  let quot : 𝒜 →+*ᵍ I.quotientGrading := SchemeHypersurfaceSubscheme.quotientMap 𝒜 F d hhom
  -- evaluation ring hom and its factorisation through the quotient
  let φ : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ := MvPolynomial.eval v
  have haeval_eq : ∀ p : MvPolynomial (Fin (n + 1)) ℂ,
      MvPolynomial.aeval v p = MvPolynomial.eval v p := by
    intro p
    simp [MvPolynomial.aeval_def]
  have haevalF : MvPolynomial.aeval v F = 0 := by
    rw [haeval_eq]
    exact hzero
  let φbarₐ : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span {F}) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (Ideal.span {F}) (MvPolynomial.aeval v) (fun a ha => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      rw [hb, map_mul, haevalF, zero_mul])
  let φbar : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) →+* ℂ := φbarₐ.toRingHom
  have hφbar : φbar.comp (quot : MvPolynomial (Fin (n + 1)) ℂ →+* _) = φ := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply]
    show φbarₐ (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}) p) = φ p
    rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]; exact haeval_eq p
  have hXi : MvPolynomial.X i ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X ℂ i
  have hu_i : IsUnit (φ (MvPolynomial.X i)) := by
    have hxi : φ (MvPolynomial.X i) = v i := by simp [φ]
    rw [hxi]
    exact isUnit_iff_ne_zero.mpr hi
  have hu_bar : IsUnit (φbar (quot (MvPolynomial.X i))) := by
    have h1 : φbar (quot (MvPolynomial.X i)) = v i := by
      have h := RingHom.congr_fun hφbar (MvPolynomial.X i)
      simp only [RingHom.comp_apply] at h
      show φbar ((quot : MvPolynomial (Fin (n + 1)) ℂ →+* _) (MvPolynomial.X i)) = v i
      rw [h]
      simp [φ]
    rw [h1]
    exact isUnit_iff_ne_zero.mpr hi
  -- the point of the quotient Proj
  let pbar : Spec ↧ℂ ⟶ Proj I.quotientGrading :=
    Stacks.ProjPoint.point I.quotientGrading φbar (quot (MvPolynomial.X i))
      (quot.map_mem hXi) zero_lt_one hu_bar
  have hpbarι : pbar ≫ H.ι = Stacks.ProjPoint.point 𝒜 φ (MvPolynomial.X i) hXi zero_lt_one hu_i := by
    have hι : H.ι = Proj.map quot
        (HomogeneousIdeal.irrelevant_le_map_of_surjective quot Ideal.Quotient.mk_surjective) :=
      scheme_hypersurface_subscheme_ι_eq_proj_map 𝒜 F d hhom
    rw [hι]
    show Stacks.ProjPoint.point I.quotientGrading φbar (quot (MvPolynomial.X i))
        (quot.map_mem hXi) zero_lt_one hu_bar ≫
      Proj.map quot (HomogeneousIdeal.irrelevant_le_map_of_surjective quot
        Ideal.Quotient.mk_surjective) = _
    rw [Stacks.ProjPoint.point_comp_map]
    exact Stacks.ProjPoint.point_congr_ringHom 𝒜 hφbar (MvPolynomial.X i) hXi
      zero_lt_one hu_bar hu_i
  have hpbase : pbar ≫ Proj.toSpecCoeff I.quotientGrading = 𝟙 (Spec ↧ℂ) := by
    show Stacks.ProjPoint.point I.quotientGrading φbar (quot (MvPolynomial.X i))
        (quot.map_mem hXi) zero_lt_one hu_bar ≫ Proj.toSpecCoeff I.quotientGrading = 𝟙 (Spec ↧ℂ)
    simp only [Stacks.ProjPoint.point, Category.assoc, Proj.awayι_toSpecCoeff,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [← Spec.map_id]
    congr 1
    rw [← CommRingCat.ofHom_id]
    congr 1
    refine RingHom.ext fun c => ?_
    have hφc : φbar (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) c) = c := by
      have h := φbarₐ.commutes c
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
      exact h
    have step1 :
        algebraMap (HomogeneousLocalization.Away I.quotientGrading (quot (MvPolynomial.X i)))
            (Localization.Away (quot (MvPolynomial.X i)))
          (algebraMap ℂ (HomogeneousLocalization.Away I.quotientGrading
            (quot (MvPolynomial.X i))) c) =
        algebraMap (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal)
          (Localization.Away (quot (MvPolynomial.X i)))
          (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) c) := by
      rw [← IsScalarTower.algebraMap_apply ℂ
          (HomogeneousLocalization.Away I.quotientGrading (quot (MvPolynomial.X i)))
          (Localization.Away (quot (MvPolynomial.X i))) c,
        ← IsScalarTower.algebraMap_apply ℂ
          (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal)
          (Localization.Away (quot (MvPolynomial.X i))) c]
    simp only [Stacks.ProjPoint.awayEval, RingHom.comp_apply, RingHom.id_apply]
    rw [step1, IsLocalization.Away.lift_eq, hφc]
  have hιbase : pbar ≫ (H.ι ≫ Proj.toSpecCoeff 𝒜) = 𝟙 (Spec ↧ℂ) := by
    have hιb : H.ι ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff I.quotientGrading :=
      scheme_hypersurface_subscheme_ι_toSpecCoeff 𝒜 F d hhom
    rw [hιb, hpbase]
  refine ⟨Over.homMk pbar hιbase, ?_⟩
  simp only [Over.homMk_left]
  rw [← Category.assoc, hpbarι]
  simp only [AlgebraicGeometry.Proj.projMap]
  set g : ComplexProjectiveSpace.UniversalGrading n →+*ᵍ 𝒜 :=
    @AlgebraicGeometry.Proj.gradedMap (Fin (n + 1)) (ULift.{0, 0} ℤ) _ ℂ _ a.toAlgebra with hg
  have hXiU : (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) ∈
      ComplexProjectiveSpace.UniversalGrading n 1 :=
    MvPolynomial.isHomogeneous_X _ i
  have hgX : g (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) =
      MvPolynomial.X i := by
    simp [hg, AlgebraicGeometry.Proj.gradedMap]
  have hu_g : IsUnit (φ (g (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n))) := by
    rw [hgX]
    exact hu_i
  have hψ : φ.comp (g : ComplexProjectiveSpace.UniversalRing n →+* _) =
      ComplexProjectiveSpace.coordinateEvaluationHom v := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · simp [φ, hg, AlgebraicGeometry.Proj.gradedMap,
        ComplexProjectiveSpace.coordinateEvaluationHom,
        ComplexProjectiveSpace.coordinateGlobalSectionsHom,
        RingHom.algebraMap_toAlgebra, ha]
    · simp [φ, hg, AlgebraicGeometry.Proj.gradedMap]
  have huψ : IsUnit (ComplexProjectiveSpace.coordinateEvaluationHom v
      (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n)) := by
    rw [ComplexProjectiveSpace.coordinateEvaluationHom_X]
    exact isUnit_iff_ne_zero.mpr hi
  have haway : Stacks.ProjPoint.awayEval (ComplexProjectiveSpace.UniversalGrading n)
        (ComplexProjectiveSpace.coordinateEvaluationHom v)
        (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) huψ =
      ComplexProjectiveSpace.awayCoordinateEvaluation v i hi := by
    refine RingHom.ext fun x => ?_
    obtain ⟨d, r, hr, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
      (ComplexProjectiveSpace.UniversalGrading n) hXiU x
    have h1 := Stacks.ProjPoint.awayEval_mk _ _ huψ hXiU d r hr
    have h2 : ComplexProjectiveSpace.awayCoordinateEvaluation v i hi
        (HomogeneousLocalization.Away.mk _ hXiU d r hr) =
        ComplexProjectiveSpace.coordinateEvaluationHom v r * (v i)⁻¹ ^ d :=
      ComplexProjectiveSpace.awayCoordinateEvaluation_mk v i hi d r (by simpa using hr)
    rw [h1, h2]
    congr 1
    simp
  have hpt : Stacks.ProjPoint.point 𝒜 φ (MvPolynomial.X i) hXi zero_lt_one hu_i =
      Stacks.ProjPoint.point 𝒜 φ
        (g (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n))
        (g.map_mem hXiU) zero_lt_one hu_g :=
    Stacks.ProjPoint.point_congr 𝒜 φ hgX.symm hXi (g.map_mem hXiU) zero_lt_one hu_i hu_g
  have hptψ : Stacks.ProjPoint.point (ComplexProjectiveSpace.UniversalGrading n)
        (φ.comp (g : ComplexProjectiveSpace.UniversalRing n →+* _))
        (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) hXiU zero_lt_one hu_g =
      Stacks.ProjPoint.point (ComplexProjectiveSpace.UniversalGrading n)
        (ComplexProjectiveSpace.coordinateEvaluationHom v)
        (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) hXiU zero_lt_one huψ :=
    Stacks.ProjPoint.point_congr_ringHom _ hψ _ hXiU zero_lt_one hu_g huψ
  have hptAt : Stacks.ProjPoint.point (ComplexProjectiveSpace.UniversalGrading n)
        (ComplexProjectiveSpace.coordinateEvaluationHom v)
        (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) hXiU zero_lt_one huψ =
      ComplexProjectiveSpace.chartIntegralProjAt v i hi := by
    show Spec.map (CommRingCat.ofHom (Stacks.ProjPoint.awayEval
          (ComplexProjectiveSpace.UniversalGrading n)
          (ComplexProjectiveSpace.coordinateEvaluationHom v)
          (MvPolynomial.X i : ComplexProjectiveSpace.UniversalRing n) huψ)) ≫
        Proj.awayι _ _ hXiU zero_lt_one =
      Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation v i hi)) ≫
        Proj.awayι _ _ hXiU zero_lt_one
    rw [haway]
  rw [hpt, Stacks.ProjPoint.point_comp_map, hptψ, hptAt]
  exact (ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv i hi).symm
  exact hXiU

end HodgeAtoms

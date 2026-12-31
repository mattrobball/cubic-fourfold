module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The integral chart morphism determines the projective class. On complex points of
the graded quotient Proj, the cubic inclusion followed by the integral projection is
injective. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.chart_injective"]
lemma cubicCoordinateChartInjective
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let π : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ⟶
        Proj (ComplexProjectiveSpace.UniversalGrading 5) :=
      @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
        (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
    (∀ (v w : Fin 6 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0),
      ComplexProjectiveSpace.chartIntegralProj v hv =
        ComplexProjectiveSpace.chartIntegralProj w hw →
      Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw) ∧
    (∀ (q₁ q₂ : ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1),
      q₁.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫ π =
        q₂.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫ π → q₁ = q₂) := by
  constructor
  · intro v w hv hw hEq
    classical
    obtain ⟨i, hi⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
    let U := Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
      (MvPolynomial.X i)
    have hpre : ComplexProjectiveSpace.chartIntegralProj v hv ⁻¹ᵁ U =
        ComplexProjectiveSpace.chartIntegralProj w hw ⁻¹ᵁ U :=
      congrArg (fun f : Spec ↧ℂ ⟶ Proj (ComplexProjectiveSpace.UniversalGrading 5) =>
        f ⁻¹ᵁ U) hEq
    have hwi : w i ≠ 0 := by
      by_contra hwi
      have hpre' := hpre
      rw [ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen
            v hv (MvPolynomial.X i) zero_lt_one
            (MvPolynomial.isHomogeneous_X (ULift ℤ) i),
          ComplexProjectiveSpace.chartIntegralProj_preimage_basicOpen
            w hw (MvPolynomial.X i) zero_lt_one
            (MvPolynomial.isHomogeneous_X (ULift ℤ) i)] at hpre'
      simp [hi, hwi] at hpre'
    have hAt : ComplexProjectiveSpace.chartIntegralProjAt v i hi =
        ComplexProjectiveSpace.chartIntegralProjAt w i hwi := by
      calc
        _ = ComplexProjectiveSpace.chartIntegralProj v hv :=
          (ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv i hi).symm
        _ = ComplexProjectiveSpace.chartIntegralProj w hw := hEq
        _ = _ := ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt w hw i hwi
    have hEval : ComplexProjectiveSpace.awayCoordinateEvaluation v i hi =
        ComplexProjectiveSpace.awayCoordinateEvaluation w i hwi := by
      let e := Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
        (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one
      letI : IsOpenImmersion e := by
        dsimp [e]
        exact Proj.instIsOpenImmersionAwayι _ _ _ _
      have hSpec := (cancel_mono e).1 hAt
      have hR : CommRingCat.ofHom (ComplexProjectiveSpace.awayCoordinateEvaluation v i hi) =
          CommRingCat.ofHom (ComplexProjectiveSpace.awayCoordinateEvaluation w i hwi) :=
        Spec.map_injective hSpec
      exact congrArg CommRingCat.Hom.hom hR
    have hRatio : ∀ j, v j / v i = w j / w i := by
      intro j
      have h := congrArg (fun f : _ →+* ℂ =>
        f (ComplexProjectiveSpace.chartCoordinate i j)) hEval
      have hvj : ComplexProjectiveSpace.awayCoordinateEvaluation v i hi
          (ComplexProjectiveSpace.chartCoordinate i j) = v j / v i := by
        rw [ComplexProjectiveSpace.chartCoordinate]
        rw [ComplexProjectiveSpace.awayCoordinateEvaluation_mk
          v i hi 1 (MvPolynomial.X j)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) j)]
        simp [div_eq_mul_inv]
      have hwj : ComplexProjectiveSpace.awayCoordinateEvaluation w i hwi
          (ComplexProjectiveSpace.chartCoordinate i j) = w j / w i := by
        rw [ComplexProjectiveSpace.chartCoordinate]
        rw [ComplexProjectiveSpace.awayCoordinateEvaluation_mk
          w i hwi 1 (MvPolynomial.X j)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) j)]
        simp [div_eq_mul_inv]
      calc
        v j / v i = ComplexProjectiveSpace.awayCoordinateEvaluation v i hi
            (ComplexProjectiveSpace.chartCoordinate i j) := hvj.symm
        _ = ComplexProjectiveSpace.awayCoordinateEvaluation w i hwi
            (ComplexProjectiveSpace.chartCoordinate i j) := h
        _ = w j / w i := hwj
    apply (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).2
    refine ⟨v i / w i, ?_⟩
    ext j
    rw [Pi.smul_apply, smul_eq_mul]
    have hj := hRatio j
    field_simp [hi, hwi] at hj ⊢
    rw [← hj]
  · intro q₁ q₂ hEq
    let R := ULift.{0, 0} ℤ
    let A := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
    let B := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) R)
    let P := ProjectiveSpace (Fin 6) (Spec (.of ℂ))
    let a : R →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
    let π : A ⟶ B := @Proj.projMap (Fin 6) R _ ℂ _ a.toAlgebra
    let πP : P ⟶ B := Limits.pullback.snd
      (Limits.terminal.from (Spec (.of ℂ))) (Limits.terminal.from B)
    have hComparison : ∃ e : A ≅ P,
        e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) =
          Proj.projToSpec (Fin 6) ℂ ∧
        e.hom ≫ πP = π := by
      let t := specULiftZIsTerminal.uniqueUpToIso Limits.terminalIsTerminal
      have h := @Proj.isPullback_projMap (Fin 6) R _ ℂ _ a.toAlgebra
      have h' := h.of_iso
        (fst' := Proj.projToSpec (Fin 6) ℂ) (snd' := π)
        (f' := Limits.terminal.from (Spec (.of ℂ)))
        (g' := Limits.terminal.from B)
        (Iso.refl A) (Iso.refl _) (Iso.refl _) t
        (by
          change Proj.projToSpec (Fin 6) ℂ ≫ 𝟙 _ =
            𝟙 _ ≫ Proj.projToSpec (Fin 6) ℂ
          rw [Category.comp_id, Category.id_comp])
        (by
          change π ≫ 𝟙 _ = 𝟙 _ ≫ π
          rw [Category.comp_id, Category.id_comp])
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      exact ⟨h'.isoPullback, h'.isoPullback_hom_fst, h'.isoPullback_hom_snd⟩
    obtain ⟨e, heBase, heProj⟩ := hComparison
    let inc := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    have hAmbient : q₁.left ≫ inc ≫ e.hom = q₂.left ≫ inc ≫ e.hom := by
      apply Limits.pullback.hom_ext
      · calc
          q₁.left ≫ inc ≫ e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) =
              q₁.left ≫ X.hom := by
                rw [HodgeAtoms.cubicHypersurfaceStructureMapFactorization
                  F hF hhom e heBase]
          _ = 𝟙 (Spec ↧ℂ) := Over.w q₁
          _ = q₂.left ≫ X.hom := (Over.w q₂).symm
          _ = q₂.left ≫ inc ≫ e.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (.of ℂ)) := by
                rw [HodgeAtoms.cubicHypersurfaceStructureMapFactorization
                  F hF hhom e heBase]
      · calc
          q₁.left ≫ inc ≫ e.hom ≫ πP = q₁.left ≫ inc ≫ π := by
            rw [heProj]
          _ = q₂.left ≫ inc ≫ π := hEq
          _ = q₂.left ≫ inc ≫ e.hom ≫ πP := by
            rw [heProj]
    have hImage : q₁.left ≫ inc = q₂.left ≫ inc := (cancel_mono e.hom).1 hAmbient
    have hClosed : IsClosedImmersion inc :=
      HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    have hMono : Mono inc := (IsClosedImmersion.iff_isFinite_and_mono inc).mp hClosed |>.2
    letI : Mono inc := hMono
    have hLeft : q₁.left = q₂.left := (cancel_mono inc).1 hImage
    exact Over.OverMorphism.ext hLeft

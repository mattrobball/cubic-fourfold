module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import Hironaka.Algebra.Proj.BaseChange
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Polynomial evaluation on a standard projective chart

Every element of the degree-zero localization of `C[x_0, ..., x_5]` away from
`x_j` is a polynomial in the normalized coordinates `x_i / x_j`. Hence every
`C`-algebra map out of the chart ring evaluates such an element as the same
polynomial in the images of the normalized coordinates. A complex point of
`Proj C[x_0, ..., x_5]` in the `j`-th chart lifts to such an algebra map.
-/

public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Evaluation of an element of a standard projective chart ring is given by a
single polynomial in the normalized chart coordinates. The chart may be formed
at any polynomial `f` equal to the `j`-th coordinate. -/
theorem awayChartPolynomial_eval (j : Fin 6) {f : MvPolynomial (Fin 6) ℂ}
    (hf : f = MvPolynomial.X j)
    (a : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f) :
    ∃ P : MvPolynomial (Fin 6) ℂ, ∀ φ : HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f →ₐ[ℂ] ℂ,
      φ a = MvPolynomial.eval (fun i => φ (HomogeneousLocalization.Away.mk _
        (hf.symm ▸ ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X ℂ j))) 1 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X ℂ i)))) P := by
  subst hf
  have hadj := TauCeti.MvPolynomial.adjoin_range_awayXRatio (R := ℂ) (σ := Fin 6) j
  obtain ⟨P, hP⟩ := Algebra.exists_mvPolynomial_eq_of_adjoin
    (f := TauCeti.MvPolynomial.awayXRatio (R := ℂ) j)
    (S := Set.range (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j)) Set.Subset.rfl
    ⟨a, by rw [hadj]; exact Algebra.mem_top⟩
  refine ⟨P, fun φ => ?_⟩
  have key : φ a = MvPolynomial.eval
      (fun i => φ (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j i)) P := by
    have h1 : φ a = φ (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j) P) := by
      rw [hP]
    rw [h1]
    have h2 : φ.comp (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j)) =
        MvPolynomial.aeval (fun i => φ (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    have h3 : (MvPolynomial.aeval (fun i => φ (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j i))) P =
        MvPolynomial.eval (fun i => φ (TauCeti.MvPolynomial.awayXRatio (R := ℂ) j i)) P := by
      simp [MvPolynomial.aeval_def]
    rw [← h3]
    exact DFunLike.congr_fun h2 P
  rw [key]
  congr 1
  congr 1
  funext i
  rw [TauCeti.MvPolynomial.awayXRatio_def]

/-- A complex point of `Proj ℂ[x_0, ..., x_5]` whose coordinates are given by a
vector `v` with `v j ≠ 0` lifts through the standard chart at `j` to a
`ℂ`-algebra map from the chart ring sending each normalized coordinate
`x_i / x_j` to `v i / v j`, compatibly with evaluation of global chart
functions. The chart may be formed at any polynomial `f` equal to `x_j`. -/
theorem awayChartEvaluation (j : Fin 6) {f : MvPolynomial (Fin 6) ℂ}
    (hf : f = MvPolynomial.X j)
    (hfmem : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1)
    (q : Spec (CommRingCat.of ℂ) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    (hqC : q ≫ Proj.projToSpec (Fin 6) ℂ = 𝟙 _)
    (v : Fin 6 → ℂ) (hv : v ≠ 0) (hjv : v j ≠ 0)
    (hcompat : q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
        (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
      ComplexProjectiveSpace.chartIntegralProj v hv) :
    ∃ (l : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f)))
      (φl : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f
        →ₐ[ℂ] ℂ)
      (hlι : l ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f hfmem
        Nat.one_pos = q)
      (hlo : l ≫ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f hfmem
        Nat.one_pos ≫ Proj.projToSpec (Fin 6) ℂ) = 𝟙 _),
      (∀ a : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f,
        Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f))).inv
            a) (Over.homMk l hlo : ComplexPoint
          (Over.mk (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) f hfmem
            Nat.one_pos ≫ Proj.projToSpec (Fin 6) ℂ))) = φl a) ∧
      ∀ i : Fin 6, φl (HomogeneousLocalization.Away.mk _ hfmem 1 (MvPolynomial.X i)
          (by simpa [MvPolynomial.mem_homogeneousSubmodule] using
            MvPolynomial.isHomogeneous_X ℂ i)) = v i / v j := by
  classical
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  letI : Algebra (ULift.{0, 0} ℤ) ℂ :=
    (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
  let gm := @Proj.gradedMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ _
  have hgmX : ∀ i : Fin 6, gm (MvPolynomial.X i) = MvPolynomial.X i :=
    fun i => Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ i
  have hxjZ : ∀ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) (ULift.{0, 0} ℤ)) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 1 :=
    fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j)
  subst hf
  revert hfmem
  rw [← hgmX j]
  intro hfmem
  have hxjC : gm (MvPolynomial.X j) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
    gm.map_mem (hxjZ j)
  have hchart : q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
        (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
      Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) ≫
        Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
          (MvPolynomial.X j) (hxjZ j) Nat.one_pos := by
    rw [hcompat, ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv j hjv]
    rfl
  have pb := Proj.isPullback_awayι_projMap (Fin 6) (ULift.{0, 0} ℤ) ℂ j
  obtain ⟨l, hl1, hl2⟩ : ∃ l : Spec (CommRingCat.of ℂ) ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))),
      l ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) hxjC Nat.one_pos = q ∧
      l ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map gm
            (MvPolynomial.X j))) =
        Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) :=
    ⟨pb.lift _ q hchart.symm, pb.lift_snd _ _ _, pb.lift_fst _ _ _⟩
  let φraw : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (gm (MvPolynomial.X j)) →+* ℂ := (Spec.preimage l).hom
  have hlφ : l = Spec.map (CommRingCat.ofHom φraw) := (Spec.map_preimage l).symm
  have hφcomp : φraw.comp (HomogeneousLocalization.Away.map gm (MvPolynomial.X j)) =
      ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv := by
    have h2 : Spec.map (CommRingCat.ofHom φraw) ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map gm
            (MvPolynomial.X j))) =
        Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) := by
      rw [← hlφ]
      exact hl2
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h2
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  have hφconst : ∀ c : ℂ, φraw ((algebraMap ℂ
      (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (gm (MvPolynomial.X j)))) c) = c := by
    intro c
    have hconst : l ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
          (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j))))) = 𝟙 _ := by
      rw [← Proj.awayι_projToSpec (Fin 6) ℂ (gm (MvPolynomial.X j)) hxjC,
        ← Category.assoc, hl1]
      exact hqC
    have hid : φraw.comp (algebraMap ℂ
          (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))) = RingHom.id ℂ := by
      have h3 : Spec.map (CommRingCat.ofHom (φraw.comp (algebraMap ℂ
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)))))) =
          Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hlφ, hconst]
        simp
      simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective h3)
    have hcc := DFunLike.congr_fun hid c
    simpa using hcc
  have hφcc : ∀ i : Fin 6, φraw (HomogeneousLocalization.Away.mk _ hfmem 1
      (MvPolynomial.X i)
      (by simpa [MvPolynomial.mem_homogeneousSubmodule] using
        MvPolynomial.isHomogeneous_X ℂ i)) = v i / v j := by
    intro i
    have hcc : HomogeneousLocalization.Away.map gm (MvPolynomial.X j)
          (ComplexProjectiveSpace.chartCoordinate j i) =
        HomogeneousLocalization.Away.mk _ hfmem 1 (MvPolynomial.X i)
          (by simpa [MvPolynomial.mem_homogeneousSubmodule] using
            MvPolynomial.isHomogeneous_X ℂ i) :=
      (HomogeneousLocalization.Away.map_mk gm (MvPolynomial.X j)
        (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j) 1 (MvPolynomial.X i)
        (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)).trans
        (by simp only [hgmX i])
    have h1 : φraw (HomogeneousLocalization.Away.mk _ hfmem 1 (MvPolynomial.X i)
          (by simpa [MvPolynomial.mem_homogeneousSubmodule] using
            MvPolynomial.isHomogeneous_X ℂ i)) =
        ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv
          (ComplexProjectiveSpace.chartCoordinate j i) := by
      rw [← hcc]
      exact DFunLike.congr_fun hφcomp _
    rw [h1, ComplexProjectiveSpace.chartCoordinate,
      ComplexProjectiveSpace.awayCoordinateEvaluation_mk v j hjv 1
        (MvPolynomial.X i) (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)]
    simp [div_eq_mul_inv]
  let φl : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (gm (MvPolynomial.X j)) →ₐ[ℂ] ℂ :=
    { φraw with commutes' := fun c => by simpa using hφconst c }
  have hlo : l ≫ (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (gm (MvPolynomial.X j)) hxjC Nat.one_pos ≫ Proj.projToSpec (Fin 6) ℂ) = 𝟙 _ := by
    rw [← Category.assoc, hl1]
    exact hqC
  refine ⟨l, φl, hl1, hlo, ?_, ?_⟩
  · intro a
    rw [ComplexPoint.evaluate_top_eq_appTop]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (l.appTop ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).inv a)) =
      φl a
    rw [← ComplexProjectiveSpace.specPreimage_apply l a]
    rfl
  · intro i
    exact hφcc i

end HodgeAtoms

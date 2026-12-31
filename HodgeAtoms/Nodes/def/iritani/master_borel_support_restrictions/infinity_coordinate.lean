module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.Algebra.DualNumber
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

local notation "PR" =>
  (pullback.snd (terminal.from S) (terminal.from (Proj (UniversalGrading 1))) :
    (Pline).left ⟶ Proj (UniversalGrading 1))

/-- A regular function is read at a complex point whose image lies in its domain by pulling it
back to `Spec ℂ`. -/
theorem evaluate_eq_appLE {Y : Over S} (V : Y.left.Opens) (c : Γ(Y.left, V))
    (y : ComplexPoint Y) (h : ⊤ ≤ y.left ⁻¹ᵁ V) :
    Point.evaluate V c y =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.left.appLE V ⊤ h) c) := by
  have hV : y.left ⁻¹ᵁ V = ⊤ := top_le_iff.mp h
  have h1 : Point.evaluate V c y =
      Point.evaluate (y.left ⁻¹ᵁ V) (y.left.app V c)
        (𝟙 (𝟙_ (Over S)) : ComplexPoint (𝟙_ (Over S))) := by
    have h2 := Point.evaluate_map (R := ℂ) y V c
      (𝟙 (𝟙_ (Over S)) : ComplexPoint (𝟙_ (Over S)))
    have h3 : Point.map y (𝟙 (𝟙_ (Over S)) : ComplexPoint (𝟙_ (Over S))) = y :=
      Category.id_comp y
    rwa [h3] at h2
  rw [h1, ComplexPoint.evaluate_eq hV, ComplexPoint.evaluate_top_eq_appTop]
  rfl

/-- Pull back of the coordinate `X₀ / X₁` along a morphism which factors through the standard
chart `X₁ ≠ 0`. -/
theorem infinityChart_appLE {A : CommRingCat.{0}}
    (ψ : HomogeneousLocalization.Away (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2)) →+* A)
    (f : Spec A ⟶ (Pline).left)
    (hf : f ≫ PR =
      Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (UniversalGrading 1)
        (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.isHomogeneous_X _ _) zero_lt_one) :
    ∃ h : ⊤ ≤ f ⁻¹ᵁ (PR ⁻¹ᵁ Proj.basicOpen (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))),
      f.appLE _ ⊤ h
        ((PR).app
          (Proj.basicOpen (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2)))
          (Proj.awayToSection (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
            (chartCoordinate (1 : Fin 2) (0 : Fin 2)))) =
        (Scheme.ΓSpecIso A).inv (ψ (chartCoordinate (1 : Fin 2) (0 : Fin 2))) := by
  let B := Proj.basicOpen (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
  let pr : (Pline).left ⟶ Proj (UniversalGrading 1) := PR
  let ι := Proj.awayι (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  have hι : ⊤ ≤ ι ⁻¹ᵁ B := 
    AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  have hpre : f ⁻¹ᵁ (pr ⁻¹ᵁ B) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hf, Scheme.Hom.comp_preimage, top_le_iff.mp hι]
    rfl
  refine ⟨hpre.ge, ?_⟩
  have hcomp : ∀ (g : Spec A ⟶ Proj (UniversalGrading 1)) (hg : f ≫ pr = g)
      (h' : ⊤ ≤ g ⁻¹ᵁ B) (s : Γ(Proj (UniversalGrading 1), B)),
      f.appLE (pr ⁻¹ᵁ B) ⊤ hpre.ge (pr.app B s) = g.appLE B ⊤ h' s := by
    intro g hg h' s
    subst hg
    rw [Scheme.Hom.comp_appLE]
    rfl
  have h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ ι) ⁻¹ᵁ B := by
    rw [Scheme.Hom.comp_preimage, top_le_iff.mp hι]
    exact le_rfl
  refine (hcomp _ hf h' _).trans ?_
  have hsplit : ι.appLE B ⊤ hι ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop =
      (Spec.map (CommRingCat.ofHom ψ) ≫ ι).appLE B ⊤ h' := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have hchart : Proj.awayToSection (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2)) ≫
      ι.appLE B ⊤ hι = (Scheme.ΓSpecIso _).inv :=
    AlgebraicGeometry.Proj.awayToSection_comp_awayι_appLE
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  have hall : Proj.awayToSection (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2)) ≫
      (Spec.map (CommRingCat.ofHom ψ) ≫ ι).appLE B ⊤ h' =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso A).inv := by
    rw [← hsplit, ← Category.assoc, hchart]
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)).symm
  exact ConcreteCategory.congr_hom hall (chartCoordinate (1 : Fin 2) (0 : Fin 2))

/-- **The coordinate at infinity on the complex projective line.** There is a regular function `c`
on an open set `D` with the following properties: at a point `[v₀ : v₁]` with `v₁ ≠ 0` its value
is `v₀ / v₁`; every complex point of `D` has this form; and there is a morphism from
`Spec ℂ[ε]` through the point `[0 : 1]` pulling `c` back to `ε`. -/
theorem exists_projectiveLine_infinity_coordinate :
    ∃ (D : (Pline).left.Opens) (c : Γ((Pline).left, D)),
      (∀ (v : Fin 2 → ℂ) (hv : v ≠ 0), v 1 ≠ 0 →
        (vectorToComplexPoint (n := 1) v hv).underlying ∈ D ∧
          Point.evaluate D c (vectorToComplexPoint (n := 1) v hv) = v 0 / v 1) ∧
      (∀ z : ComplexPoint Pline, z.underlying ∈ D →
        ∃ (v : Fin 2 → ℂ) (hv : v ≠ 0), v 1 ≠ 0 ∧ z = vectorToComplexPoint (n := 1) v hv) ∧
      ∀ (hv : (![0, 1] : Fin 2 → ℂ) ≠ 0),
        ∃ h : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ (Pline).left,
          h ≫ (Pline).hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ∧
          Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ h =
            (vectorToComplexPoint (n := 1) ![0, 1] hv).left ∧
          ∃ hh : ⊤ ≤ h ⁻¹ᵁ D, h.appLE D ⊤ hh c =
            (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv DualNumber.eps := by
  let B := Proj.basicOpen (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
  let pr : (Pline).left ⟶ Proj (UniversalGrading 1) := PR
  let ι := Proj.awayι (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  let c0 := chartCoordinate (1 : Fin 2) (0 : Fin 2)
  have hchartpt : ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0) (h1 : v 1 ≠ 0),
      (vectorToComplexPoint (n := 1) v hv).left ≫ pr =
        Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v 1 h1)) ≫ ι := by
    intro v hv h1
    show vectorToProjectiveSpace v hv ≫ pr = _
    rw [vectorToProjectiveSpace_toProj, chartIntegralProj_eq_chartIntegralProjAt v hv 1 h1]
    rfl
  have hval : ∀ (v : Fin 2 → ℂ) (h1 : v 1 ≠ 0), awayCoordinateEvaluation v 1 h1 c0 = v 0 / v 1 := by
    intro v h1
    refine (awayCoordinateEvaluation_mk v 1 h1 1 (MvPolynomial.X (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X _ _)).trans ?_
    rw [coordinateEvaluationHom_X, pow_one, div_eq_mul_inv]
  refine ⟨pr ⁻¹ᵁ B, pr.app B (Proj.awayToSection (UniversalGrading 1)
    (MvPolynomial.X (1 : Fin 2)) c0), ?_, ?_, ?_⟩
  · intro v hv h1
    obtain ⟨h, heq⟩ := infinityChart_appLE (A := CommRingCat.of ℂ) (awayCoordinateEvaluation v 1 h1)
      (vectorToComplexPoint (n := 1) v hv).left (hchartpt v hv h1)
    refine ⟨h (show (IsLocalRing.closedPoint ℂ) ∈ (⊤ : (S).Opens) from trivial), ?_⟩
    refine (evaluate_eq_appLE _ _ _ h).trans ((congrArg _ heq).trans ?_)
    rw [← hval v h1]
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id_apply _
  · intro z hz
    have : IsOpenImmersion ι :=
      Proj.instIsOpenImmersionAwayι (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
    have hrange : Set.range (z.left ≫ pr) ⊆ Set.range ι := by
      rintro _ ⟨x, rfl⟩
      have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
      have hmem : (z.left ≫ pr) x ∈ B := by
        rw [hx]
        exact hz
      have : (z.left ≫ pr) x ∈ ι.opensRange := by
        exact (Proj.opensRange_awayι (UniversalGrading 1) (MvPolynomial.X (1 : Fin 2))
          (MvPolynomial.isHomogeneous_X _ _) zero_lt_one).ge hmem
      exact this
    obtain ⟨v, hv, h1, heq⟩ := exists_coordinates_of_range_subset_chart (z.left ≫ pr) 1 hrange
    refine ⟨v, hv, h1, ?_⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Over.w z).trans (Over.w (vectorToComplexPoint (n := 1) v hv)).symm
    · exact heq.symm.trans (hchartpt v hv h1).symm
  · intro hv
    let ev : MvPolynomial (Fin 2) ℂ →+* DualNumber ℂ :=
      MvPolynomial.eval₂Hom (algebraMap ℂ (DualNumber ℂ)) ![DualNumber.eps, 1]
    let ψ := ev.comp (chartAwayPolynomialHom (n := 1) 1)
    let h : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ (Pline).left :=
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))
        (Spec.map (CommRingCat.ofHom ψ) ≫ ι) (Subsingleton.elim _ _)
    have h1 : (![0, 1] : Fin 2 → ℂ) 1 ≠ 0 := by simp
    have hψ : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp ψ =
        awayCoordinateEvaluation (![0, 1] : Fin 2 → ℂ) 1 h1 := by
      rw [← chartAwayPolynomialHom_evaluate_ratios (1 : Fin 2) ⟨![0, 1], h1⟩, ← RingHom.comp_assoc]
      congr 1
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · simp [ev, TrivSqZeroExt.algebraMap_eq_inl]
      · fin_cases j <;> simp [ev, vectorChartRatios]
    have hsnd : h ≫ pr = Spec.map (CommRingCat.ofHom ψ) ≫ ι := pullback.lift_snd _ _ _
    refine ⟨h, pullback.lift_fst _ _ _, ?_, ?_⟩
    · apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ?_
        erw [pullback.lift_fst]
        refine Eq.trans ?_ (Over.w (vectorToComplexPoint (n := 1) ![0, 1] hv)).symm
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp (algebraMap ℂ (DualNumber ℂ)) =
            RingHom.id ℂ := by
          ext r
          simp [TrivSqZeroExt.algebraMap_eq_inl]
        rw [this]
        exact Spec.map_id _
      · refine (Category.assoc _ _ _).trans ((congrArg _ hsnd).trans ?_)
        refine Eq.trans ?_ (hchartpt _ hv h1).symm
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hψ]
    · obtain ⟨hh, heq⟩ := infinityChart_appLE (A := CommRingCat.of (DualNumber ℂ)) ψ h hsnd
      refine ⟨hh, heq.trans ?_⟩
      congr 1
      show ev (chartAwayPolynomialHom (n := 1) 1 (chartCoordinate (1 : Fin 2) (0 : Fin 2))) = _
      rw [chartAwayPolynomialHom_chartCoordinate]
      simp [ev]

end HodgeAtoms

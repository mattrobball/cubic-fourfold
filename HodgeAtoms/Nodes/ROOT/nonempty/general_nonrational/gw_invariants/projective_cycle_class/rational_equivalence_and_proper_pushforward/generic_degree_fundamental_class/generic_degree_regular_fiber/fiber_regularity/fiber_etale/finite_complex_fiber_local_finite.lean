module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A projective morphism with a finite complex fiber is finite near that fiber. -/
@[blueprint "finite_complex_fiber_local_finite"]
theorem finite_complex_fiber_local_finite
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B)
    (y : ComplexPoint B)
    (hfin : Finite {x : ComplexPoint A // Point.map g x = y}) :
    ∃ V : B.left.Opens, ∃ hyV : y.underlying ∈ V,
      IsFinite (g.left ∣_ V) := by
  have hAproper : IsProper A.hom := inferInstance
  have hBproper : IsProper B.hom := inferInstance
  letI : IsProper (g.left ≫ B.hom) := by simpa using hAproper
  letI : IsSeparated B.hom := hBproper.toIsSeparated
  letI : IsProper g.left := AlgebraicGeometry.IsProper.of_comp g.left B.hom
  have hA_locallyOfFiniteType : LocallyOfFiniteType A.hom := inferInstance
  haveI : LocallyOfFiniteType (g.left ≫ B.hom) := by simpa using hA_locallyOfFiniteType
  haveI : LocallyOfFiniteType g.left :=
    AlgebraicGeometry.locallyOfFiniteType_of_comp g.left B.hom
  have hyclosed : IsClosed {y.underlying} := by
    exact (AlgebraicGeometry.pointEquivClosedPoint B.hom ⟨y.left, y.w⟩).property
  let e := AlgebraicGeometry.residueFieldIsoBase B.hom y.underlying hyclosed
  haveI : IsAlgClosed ℂ := Complex.isAlgClosed
  let e' : ℂ ≃+* B.left.residueField y.underlying :=
    RingEquiv.ofRingHom e.inv.hom e.hom.hom (by ext; simp) (by ext; simp)
  have hResidueAlgClosed : IsAlgClosed (B.left.residueField y.underlying) :=
    IsAlgClosed.of_ringEquiv ℂ _ e'
  have hpointToB :
      Spec.map e.hom ≫ B.left.fromSpecResidueField y.underlying = y.left := by
    apply AlgebraicGeometry.ext_of_apply_closedPoint_eq B.hom
    · simpa [AlgebraicGeometry.pointOfClosedPoint] using
        AlgebraicGeometry.pointOfClosedPoint_comp B.hom y.underlying hyclosed
    · exact y.w
    · calc
        _ = y.underlying := by
          simpa [AlgebraicGeometry.pointOfClosedPoint] using
            (AlgebraicGeometry.pointOfClosedPoint_apply B.hom y.underlying hyclosed
              (IsLocalRing.closedPoint ℂ))
        _ = y.left (IsLocalRing.closedPoint ℂ) := by rfl
  haveI : MorphismProperty.IsStableUnderBaseChange (@LocallyOfFiniteType) := inferInstance
  haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@LocallyOfFiniteType)
      (B.left.fromSpecResidueField y.underlying) := by
    constructor
    intro X Y Z f g f' g'
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback f' g'
  haveI : LocallyOfFiniteType (g.left.fiberToSpecResidueField y.underlying) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  let fiberPoints := @AlgebraicGeometry.pointEquivClosedPoint
    (g.left.fiber y.underlying) (B.left.residueField y.underlying)
    (inferInstance) hResidueAlgClosed (g.left.fiberToSpecResidueField y.underlying) (inferInstance)
  let closedPointToComplexPoint
      (z : closedPoints (g.left.fiber y.underlying)) :
      {x : ComplexPoint A // Point.map g x = y} := by
    let p := fiberPoints.symm z
    refine ⟨Over.homMk
      (Spec.map e.hom ≫ p.val ≫ g.left.fiberι y.underlying) ?_, ?_⟩
    ·
      calc
        _ = Spec.map e.hom ≫ p.val ≫
            (g.left.fiberι y.underlying ≫ g.left) ≫ B.hom := by
              rw [← g.w]
              simp only [Category.assoc]
        _ = Spec.map e.hom ≫ p.val ≫
            (g.left.fiberToSpecResidueField y.underlying ≫
              B.left.fromSpecResidueField y.underlying) ≫ B.hom := by
              rw [g.left.fiber_fac]
        _ = (Spec.map e.hom ≫
            (p.val ≫ g.left.fiberToSpecResidueField y.underlying)) ≫
            B.left.fromSpecResidueField y.underlying ≫ B.hom := by
              simp only [Category.assoc]
        _ = (Spec.map e.hom ≫ 𝟙 (Spec (B.left.residueField y.underlying))) ≫
            (B.left.fromSpecResidueField y.underlying ≫ B.hom) := by
              simp only [Category.assoc, p.property]
              rfl
        _ = Spec.map e.hom ≫ B.left.fromSpecResidueField y.underlying ≫ B.hom := by
              rw [Category.comp_id]
        _ = 𝟙 _ := by
              simpa [AlgebraicGeometry.pointOfClosedPoint] using
                AlgebraicGeometry.pointOfClosedPoint_comp B.hom y.underlying hyclosed
    · apply Over.OverMorphism.ext
      change Spec.map e.hom ≫ p.val ≫
        g.left.fiberι y.underlying ≫ g.left = y.left
      calc
        _ = Spec.map e.hom ≫ p.val ≫
            (g.left.fiberι y.underlying ≫ g.left) := by
              simp only [Category.assoc]
        _ = Spec.map e.hom ≫ p.val ≫
            (g.left.fiberToSpecResidueField y.underlying ≫
              B.left.fromSpecResidueField y.underlying) := by
              rw [g.left.fiber_fac]
        _ = (Spec.map e.hom ≫
            (p.val ≫ g.left.fiberToSpecResidueField y.underlying)) ≫
            B.left.fromSpecResidueField y.underlying := by
              simp only [Category.assoc]
        _ = (Spec.map e.hom ≫ 𝟙 (Spec (B.left.residueField y.underlying))) ≫
            B.left.fromSpecResidueField y.underlying := by
              simp only [Category.assoc, p.property]
              rfl
        _ = Spec.map e.hom ≫ B.left.fromSpecResidueField y.underlying := by
              rw [Category.comp_id]
        _ = y.left := hpointToB
  have hclosedPoints : (closedPoints (g.left.fiber y.underlying)).Finite := by
    have hInjective : Function.Injective closedPointToComplexPoint := by
      intro z₁ z₂ hz
      let p₁ := fiberPoints.symm z₁
      let p₂ := fiberPoints.symm z₂
      have hfirst :
          Spec.map e.hom ≫ p₁.val ≫ g.left.fiberι y.underlying =
            Spec.map e.hom ≫ p₂.val ≫ g.left.fiberι y.underlying := by
        have hleft := congrArg
          (fun x : {x : ComplexPoint A // Point.map g x = y} => x.val.left) hz
        simpa [closedPointToComplexPoint, p₁, p₂] using hleft
      have hsecond :
          Spec.map e.hom ≫ p₁.val ≫ g.left.fiberToSpecResidueField y.underlying =
            Spec.map e.hom ≫ p₂.val ≫ g.left.fiberToSpecResidueField y.underlying := by
        simp only [Category.assoc, p₁.property, p₂.property, Category.comp_id]
      have hpullback : Spec.map e.hom ≫ p₁.val = Spec.map e.hom ≫ p₂.val := by
        apply CategoryTheory.Limits.pullback.hom_ext
        · exact hfirst
        · exact hsecond
      have hpval : p₁.val = p₂.val := (cancel_epi (Spec.map e.hom)).1 hpullback
      have hp : p₁ = p₂ := Subtype.ext hpval
      exact (Equiv.injective fiberPoints.symm) hp
    haveI : Finite {x : ComplexPoint A // Point.map g x = y} := hfin
    exact Finite.of_injective closedPointToComplexPoint hInjective
  have hschemeFiber : Finite (g.left.fiber y.underlying) := by
    letI : JacobsonSpace (g.left.fiber y.underlying) :=
      LocallyOfFiniteType.jacobsonSpace (g.left.fiberToSpecResidueField y.underlying)
    have hclosed : closedPoints (g.left.fiber y.underlying) = Set.univ := by
      rw [← Set.univ_subset_iff, ← closure_closedPoints,
        closure_subset_iff_isClosed,
        ← (closedPoints (g.left.fiber y.underlying)).biUnion_of_singleton]
      exact hclosedPoints.isClosed_biUnion fun _ ↦ id
    exact Set.finite_univ_iff.mp (hclosed ▸ hclosedPoints)
  have hfiber : (g.left ⁻¹' {y.underlying}).Finite :=
    (g.left.fiberHomeo y.underlying).finite_iff.mp hschemeFiber
  obtain ⟨V, hyV, hfinite⟩ :=
    AlgebraicGeometry.exists_isFinite_morphismRestrict_of_finite_preimage_singleton
      g.left y.underlying hfiber
  exact ⟨V, hyV, hfinite⟩

end HodgeAtoms

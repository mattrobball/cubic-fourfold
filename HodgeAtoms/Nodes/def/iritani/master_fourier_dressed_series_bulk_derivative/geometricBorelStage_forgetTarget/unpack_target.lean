module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.api

/-!
# Unpacking the evaluation target of a geometric Borel stage

Extracts the associated-bundle presentation, Borel charts, and evaluation target
isomorphism of a single geometric Borel stage, transported onto the canonical
rank-one standard pair at level `s + 1`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Any geometric stable-map Borel stage at level `s` has an associated-bundle presentation over
the canonical rank-one standard pair at level `s + 1` together with an isomorphism over `Spec ℂ`
identifying `stage.P` with the `n`-fold fiber product and intertwining `stage.p` and `stage.pr`
with `geometricBorelEvaluationProjections`. -/
theorem geometricBorelStage_unpack_target
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (h : IsGeometricStableMapBorelStage Y n β s stage) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∃ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint Y.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ Y.over ⟶ (Over.map p₀.quotient.hom).obj Yb)
      (eStage : stage.P ≅ (Over.map p₀.quotient.hom).obj (∏ᶜ fun _ : Fin n => Yb)),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) ∧
      BorelAssociatedBundleChart s p₀.torsorObject.E Y.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY ∧
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := Y.over))
        p₀.torsorObject.π Yb cover ∧
      complexAnalytification.map eStage.hom ≫
        (geometricBorelEvaluationProjections s n p₀.quotient Yb eB eY).1 = stage.p ∧
      ∀ i : Fin n,
        complexAnalytification.map eStage.hom ≫
          (geometricBorelEvaluationProjections s n p₀.quotient Yb eB eY).2 i = stage.pr i := by
  intro a₀ p₀
  obtain ⟨-, -, -, -, r₁, r₀, A, -, -, -, -, -, -, hB, H', -, hSA⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n β s stage h
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let M := X.toStackOver
  let q := stackActionQuotientForget T X.stack X.action
  let D := absoluteEdidinGrahamMixedSpaces q
  let j := M.chowDimension + 1
  let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
  have hfull := IsStableMapAssociatedBorelStage.unfold Y T hT (𝟙 T) n β a s stage
    ((X.comparisons j).mixedDM a) (a.mixed D.baseAction) hB (A.diagram.stage a) (A.stage a)
    r₁ r₀ H' hSA
  dsimp only [] at hfull
  let _ := stage.hausdorff
  let _ := stage.compact
  let _ := stage.charts
  have r1 := hfull.2
  let Yb := r1.choose
  let r2 := r1.choose_spec
  let eB := r2.choose
  let r3 := r2.choose_spec
  let eY := r3.choose
  let r4 := r3.choose_spec
  let coordinates := r4.choose
  let r5 := r4.choose_spec
  let labels := r5.choose
  let r6 := r5.choose_spec
  let cover := r6.choose
  let r7 := r6.choose_spec
  have _ := r7.choose
  let r8 := r7.choose_spec
  let yr := r8.choose
  let r9 := r8.choose_spec
  have hcoord := r9.1
  have hChart := r9.2.1
  have hAss : IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (T).X) (X := Y.over)) a.pair.torsorObject.π Yb cover := by
    have h0 := r9.2.2.1
    change IsAlgebraicAssociatedBundle _ ((𝟙 (T).X ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
      _ _ _ at h0
    rwa [id_whiskerRight, Category.id_comp] at h0
  have r11 := r9.2.2.2.2
  let hInt := r11.choose
  let r12 := r11.choose_spec
  let hNoeth := r12.choose
  let r13 := r12.choose_spec
  let hProj := r13.choose
  let r14 := r13.choose_spec
  let hFT := r14.choose
  let r15 := r14.choose_spec
  let hP := r15.choose
  let r16 := r15.choose_spec
  let br := r16.choose
  let r17 := r16.choose_spec
  let ev := r17.choose
  let r18 := r17.choose_spec
  let marks := r18.choose
  let r19 := r18.choose_spec
  let lines := r19.choose
  let r20 := r19.choose_spec
  let inv := r20.choose
  have hstage_eq := r20.choose_spec
  let _ := hInt
  let _ := hNoeth
  let _ := hProj
  let _ := hFT
  obtain ⟨eStage, hep, hepr⟩ := stableMapFiniteBorelStage_target_iso Y T hT (𝟙 T) n β a s
    stage.orientation a.pair.quotient Yb eB eY hP ((X.comparisons j).mixedDM a)
    (a.mixed D.baseAction) hB (A.diagram.stage a) (A.stage a) r₁ r₀ H'
    br yr ev marks lines inv hstage_eq
  have transport : ∀ {p p₁ : EdidinGrahamGoodPair (T).X (s + 1)} (_ : p = p₁),
      letI := p.action
      letI := p.torsorObject.act
      letI := p₁.action
      letI := p₁.torsorObject.act
      ∀ (Y₁ : Over p.quotient.left)
        (eB₁ : ComplexPoint p.quotient ≃ₜ borelApproximation PUnit.{1} s)
        (eY₁ : ComplexPoint ((Over.map p.quotient.hom).obj Y₁) ≃ₜ
          borelApproximation (ComplexPoint Y.over) s)
        (coordinates₁ : ComplexPoint p.torsorObject.E ≃ₜ
          Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
        (labels₁ : ULift.{0} (Fin p.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
        (cover₁ : p.torsorObject.E ⊗ Y.over ⟶ (Over.map p.quotient.hom).obj Y₁)
        (eSt : stage.P ≅ (Over.map p.quotient.hom).obj (∏ᶜ fun _ : Fin n => Y₁)),
        (∀ u j, (coordinates₁ u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p.openTorsor.eps).left.appTop (AffineSpace.coord S (labels₁.symm (⟨0⟩, ⟨j⟩))))) →
        BorelAssociatedBundleChart s p.torsorObject.E Y.over p.quotient Y₁
          p.torsorObject.π cover₁ coordinates₁ eB₁ eY₁ →
        IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p.torsorObject.E))
          (ModObj.smul (M := (T).X) (X := Y.over))
          p.torsorObject.π Y₁ cover₁ →
        complexAnalytification.map eSt.hom ≫
          (geometricBorelEvaluationProjections s n p.quotient Y₁ eB₁ eY₁).1 = stage.p →
        (∀ i, complexAnalytification.map eSt.hom ≫
          (geometricBorelEvaluationProjections s n p.quotient Y₁ eB₁ eY₁).2 i = stage.pr i) →
        ∃ (Y' : Over p₁.quotient.left)
          (eB' : ComplexPoint p₁.quotient ≃ₜ borelApproximation PUnit.{1} s)
          (eY' : ComplexPoint ((Over.map p₁.quotient.hom).obj Y') ≃ₜ
            borelApproximation (ComplexPoint Y.over) s)
          (coordinates' : ComplexPoint p₁.torsorObject.E ≃ₜ
            Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
          (labels' : ULift.{0} (Fin p₁.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
          (cover' : p₁.torsorObject.E ⊗ Y.over ⟶ (Over.map p₁.quotient.hom).obj Y')
          (eSt' : stage.P ≅ (Over.map p₁.quotient.hom).obj (∏ᶜ fun _ : Fin n => Y')),
          (∀ u j, (coordinates' u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            ((u ≫ p₁.openTorsor.eps).left.appTop (AffineSpace.coord S (labels'.symm (⟨0⟩, ⟨j⟩))))) ∧
          BorelAssociatedBundleChart s p₁.torsorObject.E Y.over p₁.quotient Y'
            p₁.torsorObject.π cover' coordinates' eB' eY' ∧
          IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₁.torsorObject.E))
            (ModObj.smul (M := (T).X) (X := Y.over))
            p₁.torsorObject.π Y' cover' ∧
          complexAnalytification.map eSt'.hom ≫
            (geometricBorelEvaluationProjections s n p₁.quotient Y' eB' eY').1 = stage.p ∧
          (∀ i, complexAnalytification.map eSt'.hom ≫
            (geometricBorelEvaluationProjections s n p₁.quotient Y' eB' eY').2 i = stage.pr i) := by
    rintro p _ rfl Y₁ eB₁ eY₁ coordinates₁ labels₁ cover₁ eSt hc hCh hAss hp hpr
    exact ⟨Y₁, eB₁, eY₁, coordinates₁, labels₁, cover₁, eSt, hc, hCh, hAss, hp, hpr⟩
  exact transport (mkStandardStablePair_pair_eq j M.chowDimension 1 0 (s + 1)
    (by dsimp [j]; omega) (by omega)) Yb eB eY coordinates labels cover eStage
    hcoord hChart hAss hep hepr

end HodgeAtoms

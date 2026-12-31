module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the slice data of the square on which the extra property holds. -/
theorem stableMapSquare_sliceData_of_withExtra
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (P : ∀ {D E : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X D →
      StackInGroupoids.Hom E D → Prop)
    (h : stableMapUniversalSquareWith Y n β (some P)) {R : Prop} :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let B₀ := prestableCurveStack n S
    let C₀ := (universalPrestableCurve.{0} n).over S
    let q₀ := (universalPrestableCurve.{0} n).projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    (∀ (p₀ : M₀ ⟶ B₀)
      (_mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge)
      (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
      let B := (StackOver.ofSlice B₀ hBG hBS).X
      let C' := (StackOver.ofSlice C₀ hCG hCS).X
      ∀ (iM : M₀ ⟶ abs.comp Mabs)
        (iB : B₀ ⟶ abs.comp Babs)
        (iC : C₀ ⟶ abs.comp Cabs)
        (p : Mabs ⟶ Babs)
        (q : Cabs ⟶ Babs)
        (bCurve : Babs ⟶ markedCurveStack n)
        (_ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
        (_ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
        (_iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
        IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
        IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
        P (D := B) (E := C') p q → R) → R := by
  intro S M₀ B₀ C₀ q₀ pLarge abs Mabs Babs Cabs k
  rw [stableMapUniversalSquareWith_eq] at h
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq, data⟩
  exact k p₀ mp hBG hBS hCG hCS iM iB iC p q b ib ip iq
    data.1 data.2.1 data.2.2.1 data.2.2.2.2.2.2.2.2.2.2.2

end HodgeAtoms.Stack

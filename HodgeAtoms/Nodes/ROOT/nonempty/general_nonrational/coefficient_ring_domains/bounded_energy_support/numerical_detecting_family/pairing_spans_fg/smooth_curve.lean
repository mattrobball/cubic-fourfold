module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
public import HodgeAtoms.Nodes.«def».integral_projective_curve.curve_over_field_is_projective
public import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- For a height-one point `x` of a scheme proper over `ℂ`, there is a smooth projective
curve over `ℂ` mapping to `Y` whose Euler degrees compute the pairing at `x`. -/
theorem exists_smooth_curve_map {Y : Scheme.{0}} [CompactSpace Y]
    (sY : Y ⟶ Spec (.of ℂ)) [IsProper sY] (x : Y) (hx : Order.height x = 1) :
    ∃ (D : Scheme.{0}) (_ : D.Over (Spec (.of ℂ)))
      (_ : SmoothOfRelativeDimension 1 (D ↘ Spec (.of ℂ)))
      (_ : IsProjective (D ↘ Spec (.of ℂ))) (_ : ConnectedSpace D) (φ : D ⟶ Y),
      φ ≫ sY = (D ↘ Spec (.of ℂ)) ∧
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj L).eulerDegree ℂ =
          oneCyclePairing sY L ((curveEquivalence Y).symm (Finsupp.single ⟨x, hx⟩ 1)) := by
  classical
  obtain ⟨C, hO, hC, i, hic, hf, hg⟩ := exists_integral_curve_representative sY x hx
  letI : C.Over (Spec (.of ℂ)) := hO
  letI : C.IsCurveOver ℂ := hC
  letI : IsClosedImmersion i := hic
  letI : ((C.fromSpecStalk (genericPoint C)).normalization).Over (Spec (.of ℂ)) :=
    ⟨(C.fromSpecStalk (genericPoint C)).fromNormalization ≫ (C ↘ Spec (.of ℂ))⟩
  haveI : ((C.fromSpecStalk (genericPoint C)).fromNormalization).IsOver (Spec (.of ℂ)) :=
    ⟨rfl⟩
  haveI : ((C.fromSpecStalk (genericPoint C)).normalization).IsCurveOver ℂ :=
    Scheme.IsCurveOver.isCurveOver_normalization ℂ
  haveI : IsProjective (((C.fromSpecStalk (genericPoint C)).normalization) ↘ Spec (.of ℂ)) :=
    HodgeAtoms.curveOver_isProjective _
  haveI : ConnectedSpace ((C.fromSpecStalk (genericPoint C)).normalization) := inferInstance
  have hregT : TauCeti.AlgebraicGeometry.IsRegular
      ((C.fromSpecStalk (genericPoint C)).normalization) :=
    Scheme.IsCurveOver.isRegular_normalization ℂ
  haveI : AlgebraicGeometry.IsRegular ((C.fromSpecStalk (genericPoint C)).normalization) :=
    ⟨fun x => hregT.isRegularLocalRing_stalk x⟩
  haveI : Smooth (((C.fromSpecStalk (genericPoint C)).normalization) ↘ Spec (.of ℂ)) :=
    (AlgebraicGeometry.Scheme.smooth_iff_isRegular _).mpr inferInstance
  haveI : SmoothOfRelativeDimension 1
      (((C.fromSpecStalk (genericPoint C)).normalization) ↘ Spec (.of ℂ)) :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq _
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ)
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    (C.fromSpecStalk (genericPoint C)).fromNormalization ≫ i, ?_, ?_⟩
  · calc ((C.fromSpecStalk (genericPoint C)).fromNormalization ≫ i) ≫ sY
        = (C.fromSpecStalk (genericPoint C)).fromNormalization ≫ (C ↘ Spec (.of ℂ)) := by
          rw [Category.assoc, hf]
      _ = (((C.fromSpecStalk (genericPoint C)).normalization) ↘ Spec (.of ℂ)) := rfl
  · intro L
    have hm2 : TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            ((C.fromSpecStalk (genericPoint C)).fromNormalization ≫ i)).obj L) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (C.fromSpecStalk (genericPoint C)).fromNormalization).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)) := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
    have hdeg := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ) hm2
    simp only [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at hdeg
    have hm := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_fromNormalization ℂ
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L))
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at hm
    rw [hdeg, hm]
    exact (HodgeAtoms.oneCyclePairing_single_eq_eulerDegree sY L x hx C i hf hg).symm

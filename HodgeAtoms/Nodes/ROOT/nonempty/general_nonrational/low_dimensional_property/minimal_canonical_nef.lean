module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import Hironaka.Scheme.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible
import Hironaka.AnalyticSpace.KSpace

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (LineBundleClass)

namespace HodgeAtoms

/-- A minimal smooth connected projective complex surface with a nonzero global
section of its canonical sheaf has nef canonical class: `K_S·C ≥ 0` for every
integral curve `C`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef"]
theorem minimalCanonicalNef
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    [ConnectedSpace S.scheme]
    [AlgebraicGeometry.IsIntegral S.scheme]
    [IsProjective S.structureMap]
    (hSec : Nontrivial ((SheafOfModules.unit S.scheme.ringCatSheaf) ⟶
      HodgeAtoms.canonicalSheaf S.over 2))
    (hNo : ∀ (C : Scheme) [AlgebraicGeometry.IsIntegral C] (f : C ⟶ Spec ↧ℂ)
        (i : C ⟶ S.scheme) [IsClosedImmersion i]
        (hOver : i ≫ S.structureMap = f)
        (hC : topologicalKrullDim C = 1),
        ¬ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
          ℂ S.scheme S.structureMap C f i hOver hC) :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonicalClassNef S := by
  intro C _instC f i _hClI hOver hC
  letI : C.Over (Spec ↧ℂ) := ⟨f⟩
  show 0 ≤ LineBundleClass.intersectionNumber ℂ i
    (LineBundleClass.mk ⟨HodgeAtoms.canonicalSheaf S.over 2,
      HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩)
  set KdotC : ℤ := LineBundleClass.intersectionNumber ℂ i
    (LineBundleClass.mk ⟨HodgeAtoms.canonicalSheaf S.over 2,
      HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩) with hKdef
  by_contra hnot
  have hK : KdotC < 0 := by omega
  -- (1) split the canonical section off along C.
  obtain ⟨s, hs⟩ :
      ∃ s : (⟨HodgeAtoms.canonicalSheaf S.over 2,
        HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩ :
        TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme).obj.sections,
        s.val (Opposite.op ⊤) ≠ 0 := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne
      (SheafOfModules.unit S.scheme.ringCatSheaf ⟶ HodgeAtoms.canonicalSheaf S.over 2)
    have hkey : ((HodgeAtoms.canonicalSheaf S.over 2).unitHomEquiv a).val (Opposite.op ⊤) ≠ 0 ∨
        ((HodgeAtoms.canonicalSheaf S.over 2).unitHomEquiv b).val (Opposite.op ⊤) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ha0, hb0⟩ := hcon
      have hXY : ∀ (X : S.scheme.Opensᵒᵖ) (t : (HodgeAtoms.canonicalSheaf S.over 2).sections),
          t.val (Opposite.op ⊤) = 0 → t.val X = 0 := by
        intro X t htop
        have h := PresheafOfModules.sections_property t
          (Opposite.op (homOfLE (le_top : Opposite.unop X ≤ ⊤)))
        have hzero : ((canonicalSheaf S.over 2).val.map
            (Opposite.op (homOfLE (le_top : Opposite.unop X ≤ ⊤)))) 0 = 0 := map_zero _
        rw [htop] at h
        exact h.symm.trans hzero
      apply hab
      apply (HodgeAtoms.canonicalSheaf S.over 2).unitHomEquiv.injective
      refine PresheafOfModules.sections_ext _ _ fun X => ?_
      rw [hXY X _ ha0, hXY X _ hb0]
    rcases hkey with hs | hs
    · exact ⟨(HodgeAtoms.canonicalSheaf S.over 2).unitHomEquiv a, hs⟩
    · exact ⟨(HodgeAtoms.canonicalSheaf S.over 2).unitHomEquiv b, hs⟩
  obtain ⟨a, D', hD', hsupp, ⟨hiso⟩⟩ :=
    HodgeAtoms.sectionDivisorSplit S.over C i hC
      ⟨HodgeAtoms.canonicalSheaf S.over 2,
        HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩ s hs
  have hcartier : i.ker.IsEffectiveCartierIdeal :=
    HodgeAtoms.integral_curve_cartier S.over C i hC
  have hgeneric : i (genericPoint C) ∉ Set.range D'.subschemeι := by
    rwa [Scheme.IdealSheafData.range_subschemeι]
  have hd' : (0 : ℤ) ≤
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC D' hD' :=
    effective_degree_nonneg S D' hD' C f i hOver hC hgeneric
  -- (2) intersection formula for the split-off bundle.
  have hdot := degreeTensorAdditive S C f i hOver hC
  have hdotall : (∀ (L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
        Nonempty (L.obj ≅ L'.obj) →
          LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L) =
            LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L')) ∧
      (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
        LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)) =
          LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L) +
            LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk M)) ∧
      (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) (a : ℕ),
        LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
            (TauCeti.tensorPow L a)) =
          (a : ℤ) * LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L)) ∧
      (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
        TauCeti.tensorPow L 0 =
          CategoryTheory.MonoidalCategoryStruct.tensorUnit (TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme)) ∧
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial S.scheme)) = 0 := hdot
  have hdC : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker hcartier =
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
        (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
          i.ker hcartier)) := rfl
  have hdD : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC D' hD' =
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
        (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
          D' hD')) := rfl
  have hsplit : KdotC =
      (a : ℤ) * (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
          S C f i hOver hC i.ker hcartier) +
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
          S C f i hOver hC D' hD') := by
    rw [hKdef, hdotall.1 _ _ ⟨hiso⟩, hdotall.2.1, hdotall.2.2.1, hdC, hdD]
  -- (3) sign: since KdotC < 0 and the tail is ≥ 0, a ≥ 1 and C·C < 0.
  have hCCneg : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker hcartier < 0 := by
    by_contra h
    push_neg at h
    have hmul := Int.mul_nonneg (Nat.cast_nonneg a) h
    omega
  have ha1 : (1 : ℤ) ≤ (a : ℤ) := by
    by_contra h
    push_neg at h
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hsplit
    omega
  have hprod : (a : ℤ) * (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
          S C f i hOver hC i.ker hcartier) ≤
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker hcartier := by
    rw [mul_comm (a : ℤ)]
    simpa using mul_le_mul_of_nonpos_left ha1 hCCneg.le
  -- (4) adjunction plus the Euler bound.
  haveI : TauCeti.SheafOfModules.IsInvertible i.ker.toModules :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible»
      i.ker hcartier
  have hSdim : topologicalKrullDim S.scheme = 2 := by
    haveI : Nonempty S.scheme := ⟨genericPoint S.scheme⟩
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      S.structureMap
  have hS : HodgeAtoms.AlgebraicSurfaceOverField S.scheme S.structureMap :=
    ⟨inferInstance, inferInstance, inferInstance, hSdim⟩
  let hstruct : (C ↘ Spec (.of ℂ)) = f := rfl
  haveI : IsProper (C ↘ Spec (.of ℂ)) :=
    hstruct ▸ (hOver ▸ (inferInstance : IsProper (i ≫ S.structureMap)))
  have hAdj := HodgeAtoms.adjunctionGenus S hSdim hS C f i hOver hC
  have hAdj' : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker hcartier +
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
        ⟨HodgeAtoms.canonicalSheaf S.over 2,
          HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩) =
      2 * HodgeAtoms.arithmeticGenus ℂ C (le_of_eq hC) - 2 := hAdj
  have hKeq : LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
        ⟨HodgeAtoms.canonicalSheaf S.over 2,
          HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S⟩) = KdotC := rfl
  have hEb := integral_curve_euler_bound S C f i hOver hC
  have hpa : (0 : ℤ) ≤ HodgeAtoms.arithmeticGenus ℂ C (le_of_eq hC) := hEb.2.2.2.2.2.1
  -- (5) two integers each ≤ −1 with sum ≥ −2 are both −1: C is a (−1)-curve.
  have hCC : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC i.ker hcartier = -1 := by omega
  have hKC : KdotC = -1 := by omega
  have hKC2 : LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk
        ⟨HodgeAtoms.canonicalSheaf (Over.mk S.structureMap) 2,
          HodgeAtoms.canonicalSheaf_isInvertible (Over.mk S.structureMap)⟩) = -1 := hKC
  exact (hNo C f i hOver hC) ⟨hCC, hKC2⟩

end HodgeAtoms

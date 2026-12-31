module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_tangent_cotangent_dual_rank

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The numerical tangent first-Chern degree is the negative of the canonical degree on
effective numerical curve classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_degree_on_stable_maps.child2"]
theorem tangentDegreeIsNegCanonicalDegree
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (a : effectiveNumericalCurveClasses S.structureMap) :
    letI : IsProper (S.over.left ↘ Spec ↧ℂ) := inferInstanceAs (IsProper S.structureMap)
    letI : SmoothOfRelativeDimension 2 (S.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension 2 S.structureMap)
    (numericalTangentFirstChernDegree (k := ℂ) (X := S.over.left) 2 a) =
      - degreeOnNumericalQuotient S.structureMap (canonicalInvertibleSheaf S.over) a := by
  have hdet := HodgeAtoms.determinant_tangent_iso_dual_canonical S.over 2
  obtain ⟨φ, hφ⟩ :=
    HodgeAtoms.BlowupCoefficientRings.oneCyclePairing_picardHom S.structureMap
  have hdualPairing (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          S.structureMap (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L) =
        - HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          S.structureMap L := by
    rw [← hφ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L), ← hφ L]
    rw [← map_neg φ (Additive.ofMul (TauCeti.AlgebraicGeometry.LineBundleClass.mk L))]
    apply congrArg φ
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk L]
    rw [ofMul_inv]
  have hcanonicalDual :
      degreeOnNumericalQuotient S.structureMap
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual (canonicalInvertibleSheaf S.over)) a =
        - degreeOnNumericalQuotient S.structureMap (canonicalInvertibleSheaf S.over) a := by
    refine QuotientAddGroup.induction_on a.1 ?_
    intro z
    simp [degreeOnNumericalQuotient, hdualPairing]
  letI : S.over.left.Over (Spec ↧ℂ) := ⟨S.structureMap⟩
  letI : Smooth (S.over.left ↘ Spec ↧ℂ) := by
    change Smooth S.structureMap
    infer_instance
  letI : SmoothOfRelativeDimension 2 (S.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 S.structureMap)
  let cotangent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ S.over.left
  have hcotangentObj :
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ S.over.left).obj =
        S.over.left.relativeDifferentials ℂ :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ S.over.left
  let tangent := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual cotangent
  have hTangentRank : ∀ x : S.over.left, tangent.rank x = 2 := by
    intro x
    simpa [tangent, cotangent] using
      HodgeAtoms.actualTangentCotangentDualRank S.over 2 x
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank S.over.left 2 :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      tangent 2).2 hTangentRank⟩
  let T :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant S.over.left 2).obj E
  let K := canonicalInvertibleSheaf S.over
  have hIso : Nonempty (T.obj ≅ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual K).obj) := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj]
    simp only [E, tangent, cotangent,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
      K, canonicalInvertibleSheaf,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj]
    rw [hcotangentObj]
    exact hdet.1
  have hpairIso :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          S.structureMap T =
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          S.structureMap (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual K) := by
    rw [← hφ T, ← hφ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual K)]
    exact congrArg φ (congrArg Additive.ofMul
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr hIso))
  have hdegreeIso : degreeOnNumericalQuotient S.structureMap T a =
      degreeOnNumericalQuotient S.structureMap (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual K) a := by
    refine QuotientAddGroup.induction_on a.1 ?_
    intro z
    simp [degreeOnNumericalQuotient, hpairIso]
  change degreeOnNumericalQuotient S.structureMap T a =
      -degreeOnNumericalQuotient S.structureMap K a
  rw [hdegreeIso, hcanonicalDual]

end HodgeAtoms

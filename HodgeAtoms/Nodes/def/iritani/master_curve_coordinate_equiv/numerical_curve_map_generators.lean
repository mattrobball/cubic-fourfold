module

public meta import HodgeAtoms.Blueprint.Attr
import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Numerical classes of smooth connected projective curve maps generate over the integers. -/
@[blueprint "numerical_curve_map_generators"]
theorem numericalCurveMapGenerators (Y : Over Base) [IsProper Y.hom]
    (P : AddSubgroup (oneCycleGroup Y.left ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
        (oneCyclePairing Y.hom L).ker)))
    (hf : ∀ (C : Over Base) [ConnectedSpace C.left]
      [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
      [AlgebraicGeometry.IsNoetherian C.left] (f : C ⟶ Y),
      numericalCurveClassOfMap Y.hom f.left ∈ P) : P = ⊤ := by
  classical
  have heff (β : ↥(projectiveEffectiveCurveHomology Y)) :
      integralToNumericalCurveClass Y β ∈ P := by
    suffices ∀ x (hx : x ∈ AddSubmonoid.closure {γ | IsOrientedProjectiveCurveImage Y γ}),
        integralToNumericalCurveClass Y
          ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ ∈ P from
      this β.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact β.2)
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ :=
        isOrientedProjectiveCurveImage_iff.mp hx
      have : ConnectedSpace C.left := hConnected
      have : SmoothOfRelativeDimension 1 C.hom := hSmooth
      have : IsProjective C.hom := hProjective
      have : AlgebraicGeometry.IsNoetherian C.left := Scheme.Hom.isNoetherian_of_field C.hom
      rw [integralToNumericalCurveClass_apply_generator Y C f c hc]
      exact hf C f
    | zero =>
      show integralToNumericalCurveClass Y (0 : ↥(projectiveEffectiveCurveHomology Y)) ∈ P
      rw [map_zero]
      exact P.zero_mem
    | add x y hx hy h₁ h₂ =>
      show integralToNumericalCurveClass Y
        ((⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
          ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩ :
          ↥(projectiveEffectiveCurveHomology Y))) ∈ P
      rw [map_add]
      exact P.add_mem h₁ h₂
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  let q := QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
    (oneCyclePairing Y.hom L).ker)
  let e := curveEquivalence Y.left
  apply top_unique
  intro d _
  refine QuotientAddGroup.induction_on d ?_
  intro z
  obtain ⟨v, rfl⟩ := e.symm.surjective z
  change q (e.symm v) ∈ P
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact P.zero_mem
  | add x y hx hy => rw [map_add, map_add]; exact P.add_mem hx hy
  | single p b =>
    have hb : Finsupp.single p b = b • Finsupp.single p (1 : ℤ) := by
      rw [Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
    rw [hb, map_zsmul, map_zsmul]
    apply P.zsmul_mem
    have he : q (e.symm (Finsupp.single p 1)) ∈ effectiveNumericalCurveClasses Y.hom :=
      curveCycle_mem_effectiveNumericalCurveClasses Y.hom p.1 p.2
    obtain ⟨β, hβ⟩ := integralToNumericalCurveClass_surjective Y _ he
    rw [← hβ]
    exact heff β

end HodgeAtoms

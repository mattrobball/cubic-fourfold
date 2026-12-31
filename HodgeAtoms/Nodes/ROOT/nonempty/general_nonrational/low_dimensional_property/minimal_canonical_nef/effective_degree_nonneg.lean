module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisor_intersection_number
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

/-- Let `S` be a smooth connected projective surface over `ℂ`, with integral curves and
intersection numbers `L·C = deg(L|_C) = χ(C, L|_C) − χ(C, O_C)` as in
`curveIntersectionNumber`. Let `D'` be an effective Cartier divisor on `S`, and let `C` be
an integral curve on `S` whose generic point does not lie in `D'`. Then `O_S(D')·C ≥ 0`.

`O_S(D')·C` is `divisorIntersectionNumber`: the intersection of the invertible sheaf of the
effective Cartier ideal `D'` with `C`, in the sense fixed by `curveIntersectionNumber`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg"]
theorem effective_degree_nonneg
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    [ConnectedSpace S.scheme]
    (D' : S.scheme.IdealSheafData)
    (hD' : D'.IsEffectiveCartierIdeal)
    (C : Scheme) [IsIntegral C]
    (f : C ⟶ Spec ↧ℂ)
    (i : C ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hC : topologicalKrullDim C = 1)
    (hgeneric : i (genericPoint C) ∉ Set.range D'.subschemeι) :
    0 ≤
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
        S C f i hOver hC D' hD' := by
  letI : C.Over (Spec ↧ℂ) := ⟨f⟩
  letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
  haveI : IsGrothendieckProjective S.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
  haveI : IsProper S.structureMap := inferInstance
  haveI : IsProper i := inferInstance
  have hCproper : IsProper (C ↘ Spec ↧ℂ) := by
    have hcomp : IsProper (i ≫ S.structureMap) := inferInstance
    rwa [hOver] at hcomp
  haveI : IsProper (C ↘ Spec (.of ℂ)) := hCproper
  have hCqc : QuasiCompact (C ↘ Spec ↧ℂ) := inferInstance
  haveI : QuasiCompact (C ↘ Spec (.of ℂ)) := hCqc
  have _integralProjectiveCurve : C.IsCurveOver ℂ := by
    rw [Scheme.isCurveOver_iff]
    exact ⟨inferInstance, hCproper, hC⟩
  have hsec := nonzero_restriction_section S.scheme S.structureMap C hC i D' hD' hgeneric
  let eff := HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» D' hD'
  let M : C.Modules := (Scheme.Modules.pullback i).obj eff.obj
  have hne : ∃ t : Γ(M, ⊤), t ≠ 0 := ⟨_, hsec⟩
  have hconv : ∃ s : M.sections, s.val (Opposite.op ⊤) ≠ 0 := by
    obtain ⟨t, ht⟩ := hne
    refine ⟨PresheafOfModules.sectionsMk (M := M.val)
      (fun W => M.val.map (homOfLE le_top : W.unop ⟶ ⊤).op t) ?_, ?_⟩
    · intro W W' i
      let jW : Opposite.op (⊤ : C.Opens) ⟶ W := (homOfLE le_top : W.unop ⟶ ⊤).op
      let jW' : Opposite.op (⊤ : C.Opens) ⟶ W' := (homOfLE le_top : W'.unop ⟶ ⊤).op
      have hcomp : jW ≫ i = jW' := Subsingleton.elim _ _
      rw [← PresheafOfModules.map_comp_apply M.val jW i t, hcomp]
    · show M.val.map (homOfLE le_top : (⊤ : C.Opens) ⟶ ⊤).op t ≠ 0
      have h1 : M.val.map (homOfLE le_top : (⊤ : C.Opens) ⟶ ⊤).op t
          = M.val.map (𝟙 (Opposite.op ⊤)) t :=
        PresheafOfModules.congr_map_apply M.val (Subsingleton.elim _ _) t
      have h2 : M.val.map (𝟙 (Opposite.op ⊤)) t = t :=
        CategoryTheory.ConcreteCategory.congr_hom (M.val.map_id (Opposite.op ⊤)) t
      rw [h1, h2]
      exact ht
  obtain ⟨s, hs⟩ := hconv
  have hdeg := «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg» C hC M s hs 2 (le_refl 2)
  unfold HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisorIntersectionNumber
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk,
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
    TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj]
  exact hdeg

end

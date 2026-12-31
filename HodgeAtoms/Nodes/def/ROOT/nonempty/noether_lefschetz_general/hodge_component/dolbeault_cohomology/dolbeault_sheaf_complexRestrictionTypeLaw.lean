module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.restriction_to_open
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

@[expose] public section

open Set
open scoped Manifold ContDiff

universe u v

/-- Restriction of a smooth form of type `(p,q)` to an open subset remains of type `(p,q)`.
The map in the statement is the existing `HodgeAtoms.restrictionToOpen` on the underlying real
manifold, transported along the existing identification of `smoothKForms` with
`complexValuedForms`. The source and target type conditions are the existing pointwise
pointwise type eigenspaces. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.restriction_type_law"]
theorem HodgeAtoms.restrictionPreservesTypePQ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (U : TopologicalSpace.Opens Y) (p q : ℕ)
    (η : (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap)) :
    letI : IsManifold 𝓘(ℝ, E) ω Y := by
      have hG : contDiffGroupoid ω 𝓘(ℂ, E) ≤ contDiffGroupoid ω 𝓘(ℝ, E) := by
        rw [StructureGroupoid.le_iff]
        intro e he
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he ⊢
        obtain ⟨h1, h2⟩ := he
        simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          range_id, inter_univ, preimage_id_eq, Function.comp_id, Function.id_comp] at h1 h2 ⊢
        exact ⟨(h1.restrict_scalars ℝ).of_le le_top,
          (h2.restrict_scalars ℝ).of_le le_top⟩
      have : HasGroupoid Y (contDiffGroupoid ω 𝓘(ℝ, E)) :=
        hasGroupoid_of_le (G₁ := contDiffGroupoid ω 𝓘(ℂ, E)) inferInstance hG
      exact IsManifold.mk' _ _ _
    letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).property.1
    let formsY := HodgeAtoms.smoothKForms (E := E) Y
    let formsU := HodgeAtoms.smoothKForms (E := E) U
    let hY : ∀ k : ℕ, formsY.1 k =
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k :=
        fun k => congrFun formsY.property.2.2.2.1.2 k
    let hU : ∀ k : ℕ, formsU.1 k =
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) U).1 k :=
        fun k => congrFun formsU.property.2.2.2.1.2 k
    let iY : ∀ k : ℕ, formsY.1 k ≃ₗ[ℂ]
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k :=
        fun k => LinearEquiv.ofEq _ _ (hY k)
    let iU : ∀ k : ℕ, formsU.1 k ≃ₗ[ℂ]
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) U).1 k :=
        fun k => LinearEquiv.ofEq _ _ (hU k)
    ((iU (p + q)).symm
      ((HodgeAtoms.restrictionToOpen 𝓘(ℝ, E)).1.1 Y U (p + q)
        (iY (p + q) η.1))) ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ U := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl U).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E U).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) U (p + q)).toLinearMap) := by
  classical
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  let I : ModelWithCorners ℝ E E := 𝓘(ℝ, E)
  let formsY := HodgeAtoms.smoothKForms (E := E) Y
  let formsU := HodgeAtoms.smoothKForms (E := E) U
  let hY : ∀ k : ℕ, formsY.1 k =
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k :=
    fun k => congrFun formsY.property.2.2.2.1.2 k
  let hU : ∀ k : ℕ, formsU.1 k =
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) U).1 k :=
    fun k => congrFun formsU.property.2.2.2.1.2 k
  let iY : ∀ k : ℕ, formsY.1 k ≃ₗ[ℂ]
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 k :=
    fun k => LinearEquiv.ofEq _ _ (hY k)
  let iU : ∀ k : ℕ, formsU.1 k ≃ₗ[ℂ]
      (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) U).1 k :=
    fun k => LinearEquiv.ofEq _ _ (hU k)
  have htypeY := (HodgeAtoms.mem_smoothFormsOfTypePQ_iff Y p q η.1).mp η.2
  have hid : ∀ (x : U),
      (mfderiv I I (Subtype.val : U → Y) x : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := by
    intro x
    have hd : MDifferentiableAt I I (Subtype.val : U → Y) x :=
      (contMDiff_subtype_val (I := I) (n := ∞) x).mdifferentiableAt (by simp)
    refine hd.mfderiv_abuse.trans ?_
    have hxt : chartAt E x.1 x.1 ∈ (chartAt E x).target :=
      (chartAt E x.1).map_subtype_source ⟨x⟩ (mem_chart_source E x.1)
    have hmem : I.symm ⁻¹' (chartAt E x).target ∩ Set.range I ∈
        nhdsWithin (I (chartAt E x.1 x.1)) (Set.range I) :=
      Filter.inter_mem (nhdsWithin_le_nhds (I.continuous_symm.continuousAt.preimage_mem_nhds
        ((chartAt E x).open_target.mem_nhds (by rw [I.left_inv]; exact hxt))))
        self_mem_nhdsWithin
    have hpt : ∀ z ∈ I.symm ⁻¹' (chartAt E x).target ∩ Set.range I,
        writtenInExtChartAt I I x (Subtype.val : U → Y) z = id z := by
      rintro z ⟨hz, hzr⟩
      have h1 : (((chartAt E x).symm (I.symm z) : U) : Y) =
          (chartAt E x.1).symm (I.symm z) :=
        (chartAt E x.1).subtypeRestr_symm_apply ⟨x⟩ hz
      have h2 : I.symm z ∈ (chartAt E x.1).target :=
        (chartAt E x.1).subtypeRestr_target_subset ⟨x⟩ hz
      change I (chartAt E x.1 (((chartAt E x).symm (I.symm z) : U) : Y)) = z
      rw [h1, (chartAt E x.1).right_inv h2, I.right_inv hzr]
    change fderivWithin ℝ (writtenInExtChartAt I I x (Subtype.val : U → Y))
      (Set.range I) (I (chartAt E x.1 x.1)) = ContinuousLinearMap.id ℝ E
    rw [Filter.EventuallyEq.fderivWithin_eq
      (Filter.eventuallyEq_of_mem hmem hpt)
      (hpt _ ⟨by rw [Set.mem_preimage, I.left_inv]; exact hxt, Set.mem_range_self _⟩)]
    exact fderivWithin_id (I.uniqueDiffOn _ (Set.mem_range_self _))
  have hres : ∀ (a : E [⋀^Fin (p + q)]→L[ℝ] ℂ) (x : U),
      a.compContinuousLinearMap (mfderiv I I (Subtype.val : U → Y) x : E →L[ℝ] E) = a := by
    intro a x
    ext v
    exact congrArg a (funext fun j =>
      congrArg (fun L : E →L[ℝ] E => L (v j)) (hid x))
  have hval : ∀ x : U,
      ((((iU (p + q)).symm
        ((HodgeAtoms.restrictionToOpen I).1.1 Y U (p + q)
          (iY (p + q) η.1)) : formsU.1 (p + q)) :
        ∀ x : U, TangentSpace I x [⋀^Fin (p + q)]→L[ℝ] ℂ) x) =
        ((η.1 : formsY.1 (p + q)) :
          ∀ x : Y, TangentSpace I x [⋀^Fin (p + q)]→L[ℝ] ℂ) x.1 := by
    intro x
    exact ((HodgeAtoms.restrictionToOpen I).property.1 Y U (p + q)
      (iY (p + q) η.1) x).trans (hres _ x)
  rw [HodgeAtoms.mem_smoothFormsOfTypePQ_iff]
  intro x
  rw [hval x]
  exact htypeY x.1


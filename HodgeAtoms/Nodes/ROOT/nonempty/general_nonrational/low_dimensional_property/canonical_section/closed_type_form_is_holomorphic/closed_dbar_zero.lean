module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.closed_forms_of_type_pq
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complexOpenRestriction
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

@[expose] public section

open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold
open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- A closed smooth form of type `(2, 0)` is annihilated by `∂̄` on the top open. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic.closed_dbar_zero"]
theorem closedFormDbarZero
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin 2 → ℂ) Y] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y]
    (om : HodgeAtoms.closedFormsOfTypePQ (E := Fin 2 → ℂ) Y 2 0) :
    (ofComplexManifold (Fin 2 → ℂ) (↥(⊤ : Opens Y))).delBarType (F := ℂ) 2 0
      (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y) 2 0 om.1) = 0 := by
  letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 2 → ℂ)) rfl Y).2.1
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) Y
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) Y (2 + 0)
  let T := J.typeForms (F := ℂ) 2 0
  let φ : T := ⟨e om.1.1, om.1.2⟩
  have htype : φ.val.IsOfType J 2 0 := (J.mem_typeForms 2 0 φ.val).mp φ.property
  have hclosed : φ.val ∈ TauCeti.complexClosedForms 𝓘(ℝ, Fin 2 → ℂ) Y (2 + 0) := by
    rw [TauCeti.mem_complexClosedForms, ← TauCeti.complexMextDerivₗ_apply]
    exact om.2
  have hml : TauCeti.mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) (2 + 0) φ.val = 0 :=
    (TauCeti.mem_complexClosedForms _ _).mp hclosed
  have hdel : J.delBar φ.val = 0 := by
    rw [htype.delBar_eq, hml, map_zero]
  have hdelType : J.delBarType 2 0 φ = 0 :=
    (TauCeti.Dolbeault.mem_closedForms_iff_delBarType_eq_zero 2 0 φ).mp
      ((TauCeti.Dolbeault.mem_closedForms 2 0 φ).mpr hdel)
  -- The TauCeti type form of the restriction to the top open.
  letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (↥(⊤ : Opens Y)) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 2 → ℂ)) rfl (↥(⊤ : Opens Y))).2.1
  let J' : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) (↥(⊤ : Opens Y)) :=
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (↥(⊤ : Opens Y))
  let ξ : J'.typeForms (F := ℂ) 2 0 :=
    ⟨HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) (↥(⊤ : Opens Y)) (2 + 0)
        (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y) 2 0 om.1).1,
      (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y) 2 0 om.1).2⟩
  have hu : ContMDiff (𝓘(ℝ, Fin 2 → ℂ)) (𝓘(ℝ, Fin 2 → ℂ)) ∞ (Subtype.val : (↥(⊤ : Opens Y)) → Y) :=
    contMDiff_subtypeVal
  have hJ : TauCeti.IsPseudoholomorphic J' J (Subtype.val : (↥(⊤ : Opens Y)) → Y) :=
    TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val (⊤ : Opens Y)
  -- The restricted type form is the TauCeti pullback of `φ`.
  have hξ : ξ = TauCeti.SmoothAlmostComplexStructure.mpullbackType hu hJ 2 0 φ := by
    apply Subtype.ext
    rw [TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType]
    apply Subtype.ext
    funext x
    ext v
    rw [TauCeti.SmoothForm.mpullback_apply]
    have hm : om.1.1.val ∈
        (HodgeAtoms.complexValuedForms 𝓘(ℝ, Fin 2 → ℂ) Y).1 (2 + 0) :=
      (le_of_eq (congrFun
        (HodgeAtoms.smoothKForms (E := Fin 2 → ℂ) Y).property.2.2.2.1.2 (2 + 0))) om.1.1.property
    have hrestrict := (HodgeAtoms.restrictionToOpen 𝓘(ℝ, Fin 2 → ℂ)).2.1
      Y (⊤ : Opens Y) (2 + 0) ⟨om.1.1.val, hm⟩ x
    exact congrArg (fun a : (Fin 2 → ℂ) [⋀^Fin (2 + 0)]→L[ℝ] ℂ => a v) hrestrict
  have hdelU : J'.delBarType 2 0 ξ = 0 := by
    rw [hξ, TauCeti.SmoothAlmostComplexStructure.delBarType_mpullbackType J' hu hJ 2 0 φ,
      hdelType, map_zero]
  -- Replicate the transports in the type-form representation on `↥⊤`.
  let e₀ := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) (↥(⊤ : Opens Y)) (2 + 0)
  let e₁ := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ)
    (↥(⊤ : Opens Y)) (2 + (0 + 1))
  let P := J'.typeForms (F := ℂ) 2 0
  let Q := J'.typeForms (F := ℂ) 2 (0 + 1)
  let P' := P.comap e₀.toLinearMap
  let Q' := Q.comap e₁.toLinearMap
  let eP : P' ≃ₗ[ℂ] P := LinearEquiv.ofSubmodules e₀ P' P (by
    ext φ
    simp [P', P])
  let eQ : Q' ≃ₗ[ℂ] Q := LinearEquiv.ofSubmodules e₁ Q' Q (by
    ext φ
    simp [Q', Q])
  show eQ.symm.toLinearMap.comp ((J'.delBarType (F := ℂ) 2 0).comp eP.toLinearMap)
      (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y) 2 0 om.1) = 0
  simp only [LinearMap.comp_apply]
  have heP : eP.toLinearMap (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y)
      2 0 om.1) = ξ := by
    apply Subtype.ext
    rfl
  rw [heP, hdelU, map_zero]

end HodgeAtoms


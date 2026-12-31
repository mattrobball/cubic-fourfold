module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic.top_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic.closed_dbar_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic.holomorphic_kernel
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType

@[expose] public section

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- `closedTypeTopRestriction` read for a closed form of type `(2,0)`: restricting `om` to the
top open does not change its values. Kept as its own declaration so that the type check
taking `om.1` to the native Tau Ceti `typeForms` has its own heartbeat budget. -/
private theorem closedFormTopRestriction
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin 2 → ℂ) Y] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y]
    (om : HodgeAtoms.closedFormsOfTypePQ (E := Fin 2 → ℂ) Y 2 0)
    (y : (⊤ : Opens Y)) (v : Fin 2 → (Fin 2 → ℂ)) :
    (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y) 2 0 om.1).1.1 y v =
      om.1.1.1 y.1 v :=
  HodgeAtoms.closedTypeTopRestriction Y om.1 y v

/-- A closed smooth form of type `(2,0)` on a complex surface is a holomorphic
2-form: there is a section `s` of the sheaf `Ω²_{M,hol}` of holomorphic 2-forms
whose value at every point, applied to any two model tangent vectors, equals the
value of `φ` there. Here `φ` is a closed smooth complex 2-form (Tau Ceti
`complexClosedForms`) of type `(2,0)` for the almost complex structure of the
complex manifold (Tau Ceti `IsOfType`). -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic"]
theorem closedTypeFormIsHolomorphic
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin 2 → ℂ) Y] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ Y]
    (φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 2 → ℂ) Y (2 + 0))
    (hφ : φ.val.IsOfType (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) Y)
      2 0) :
    ∃ s : (HodgeAtoms.holomorphicFormSheaf 2 2 Y).val.obj (op (⊤ : Opens Y)),
      ∀ (y : (⊤ : Opens Y)) (v : Fin 2 → (Fin 2 → ℂ)),
        φ.val.val y.1 v =
          HodgeAtoms.holomorphicFormValue 2 2 Y (⊤ : Opens Y) s y v := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) Y
  have hval : HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) Y (2 + 0) φ.1 =
      φ.val :=
    rfl
  have hT : φ.1 ∈ (J.typeForms (F := ℂ) 2 0).comap
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) Y (2 + 0)).toLinearMap := by
    change HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) Y (2 + 0) φ.1 ∈
      J.typeForms (F := ℂ) 2 0
    rw [hval]
    exact (J.mem_typeForms 2 0 φ.val).2 hφ
  have h2 : TauCeti.complexMextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) (2 + 0)
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 2 → ℂ) Y (2 + 0) φ.1) = 0 := by
    rw [TauCeti.complexMextDerivₗ_apply, hval]
    exact (TauCeti.mem_complexClosedForms _ _).mp φ.2
  let om : HodgeAtoms.closedFormsOfTypePQ (E := Fin 2 → ℂ) Y 2 0 := ⟨⟨φ.1, hT⟩, h2⟩
  have hd := HodgeAtoms.closedFormDbarZero Y om
  obtain ⟨s, hs⟩ := HodgeAtoms.holomorphicKernelSection Y _ hd
  refine ⟨s, fun y v => ?_⟩
  rw [← hval]
  exact (closedFormTopRestriction Y om y v).symm.trans (hs y v)

end HodgeAtoms

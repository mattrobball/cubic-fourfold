module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating

@[expose] public section

open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold
open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- A smooth form of type `(2, 0)` on the top open that is killed by `∂̄` is the
evaluation of a holomorphic section. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic.holomorphic_kernel"]
theorem holomorphicKernelSection
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin 2 → ℂ) Y] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y]
    (al : (ofComplexManifold (Fin 2 → ℂ) (↥(⊤ : Opens Y))).typeForms (F := ℂ) 2 0)
    (hal : (ofComplexManifold (Fin 2 → ℂ) (↥(⊤ : Opens Y))).delBarType (F := ℂ) 2 0 al = 0) :
    ∃ s : (HodgeAtoms.holomorphicFormSheaf 2 2 Y).val.obj (op (⊤ : Opens Y)),
      ∀ (y : (⊤ : Opens Y)) (v : Fin 2 → (Fin 2 → ℂ)),
        al.1.1 y v =
          HodgeAtoms.holomorphicFormValue 2 2 Y (⊤ : Opens Y) s y v := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let forgetScalars := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
  letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
  let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin 2 → ℂ) Y 2
  let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj D
  obtain ⟨e, heval, _, _, hker, _, _, _⟩ := HodgeAtoms.localDolbeaultExactness 2 2 Y
  let α : (L.X 0).obj.obj (op (⊤ : Opens Y)) := al
  have hzero : (L.d 0 1).hom.app (op (⊤ : Opens Y)) α = 0 := by
    change (ofComplexManifold (Fin 2 → ℂ) (↥(⊤ : Opens Y))).delBarType (F := ℂ) 2 0 α = 0
    exact hal
  obtain ⟨s, hs⟩ := (hker (⊤ : Opens Y) α).mp hzero
  refine ⟨s, ?_⟩
  intro y v
  have hv := heval (⊤ : Opens Y) s y v
  rw [hs] at hv
  unfold HodgeAtoms.holomorphicFormValue
  exact hv

end HodgeAtoms

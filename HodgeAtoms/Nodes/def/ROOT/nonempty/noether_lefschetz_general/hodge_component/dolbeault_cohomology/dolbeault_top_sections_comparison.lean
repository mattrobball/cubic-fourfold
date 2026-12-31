module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison_components
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison_differential

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-- Evaluate the Dolbeault sheaves on the terminal open, and identify the forms on that open
with the native Tau Ceti forms on the whole manifold by their pointwise values. -/
@[blueprint "dolbeault_top_sections_comparison"]
theorem HodgeAtoms.dolbeaultTopSectionsComparison
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p : ℕ) :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let forgetScalars := forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u}
    let eval := (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens Y))
    letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (HodgeAtoms.dolbeaultSheafComplex (E := E) Y p)
    let G := (eval.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
    let K := (forgetScalars.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.dolbeaultComplex E Y ℂ p)
    ∃ e : G ≅ K, ∀ (r : ℕ) (s : G.X r) (x : Y) (v : Fin (p + r) → E),
      let t := (TauCeti.dolbeaultComplexXIso (E := E) (M := Y) (F := ℂ) p r).hom
        ((e.hom.f r) s)
      (show ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms
        (F := ℂ) p r) from t).val.val x v = s.val.val ⟨x, trivial⟩ v := by
  classical
  obtain ⟨e, hvalue⟩ := HodgeAtoms.dolbeaultTopSectionsComparisonComponents (E := E) Y p
  have hcompat := HodgeAtoms.dolbeaultTopSectionsComparisonDifferential
    (E := E) Y p e hvalue
  refine ⟨HomologicalComplex.Hom.isoOfComponents e hcompat, ?_⟩
  simpa only [HomologicalComplex.Hom.isoOfComponents_hom_f] using hvalue

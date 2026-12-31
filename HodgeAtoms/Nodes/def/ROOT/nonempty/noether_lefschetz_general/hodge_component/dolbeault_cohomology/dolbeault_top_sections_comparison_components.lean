module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison_components.native_top_pullback

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

@[blueprint "dolbeault_top_sections_comparison_components"]
theorem HodgeAtoms.dolbeaultTopSectionsComparisonComponents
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
    ∃ e : ∀ r : ℕ, G.X r ≅ K.X r,
      ∀ (r : ℕ) (s : G.X r) (x : Y) (v : Fin (p + r) → E),
        let t := (TauCeti.dolbeaultComplexXIso (E := E) (M := Y) (F := ℂ) p r).hom
          ((e r).hom s)
        (show ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms
          (F := ℂ) p r) from t).val.val x v = s.val.val ⟨x, trivial⟩ v := by
  intro J forgetScalars eval L G K
  refine ⟨fun r => ?_, ?_⟩
  · let e := (HodgeAtoms.dolbeaultTopSectionsComparisonComponents_nativeTopPullback
        (E := E) Y p r).choose
    exact e.toAddEquiv.toAddCommGrpIso ≪≫
      forgetScalars.mapIso (TauCeti.dolbeaultComplexXIso (E := E) (M := Y) (F := ℂ) p r).symm
  · intro r s x v
    let h := HodgeAtoms.dolbeaultTopSectionsComparisonComponents_nativeTopPullback
      (E := E) Y p r
    let i := TauCeti.dolbeaultComplexXIso (E := E) (M := Y) (F := ℂ) p r
    change (i.hom (i.inv (h.choose s))).val.val x v = s.val.val ⟨x, trivial⟩ v
    rw [ModuleCat.hom_inv_apply]
    exact DFunLike.congr_fun (h.choose_spec s x) v

end

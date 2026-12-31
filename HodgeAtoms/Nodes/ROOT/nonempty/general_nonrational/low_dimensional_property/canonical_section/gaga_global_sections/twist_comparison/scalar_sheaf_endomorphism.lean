module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-- A scalar acting through sections of a ring sheaf induces an endomorphism of a module sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism"]
noncomputable def scalarSheafEndomorphism (X₀ : TopCat.{0}) (R₀ : Sheaf (Opens.grothendieckTopology X₀) RingCat.{0})
    (U₀ : (Opens X₀)ᵒᵖ) (iU₀ : ∀ U : (Opens X₀)ᵒᵖ, U₀ ⟶ U)
    (ρ : ℂ →+* R₀.obj.obj U₀) (M : SheafOfModules R₀) (z : ℂ) :
    (SheafOfModules.toSheaf R₀).obj M ⟶ (SheafOfModules.toSheaf R₀).obj M :=
  let r : ∀ U : (Opens X₀)ᵒᵖ, ℂ →+* R₀.obj.obj U := fun U =>
    (R₀.obj.map (iU₀ U)).hom.comp ρ
  ⟨{ app := fun U => (((M.val.obj U).smul.comp (r U)) z).asHom
     naturality := by
      intro U V f
      ext x
      have hres : (R₀.obj.map f).hom (r U z) = r V z := by
        simp only [r, RingHom.comp_apply, ← RingCat.comp_apply, ← Functor.map_comp]
        exact congrArg (fun g => (R₀.obj.map g).hom (ρ z)) (Subsingleton.elim _ _)
      have := M.val.map_smul f (r U z) x
      rw [hres] at this
      exact this.symm }⟩

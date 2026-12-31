module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.compatible_injective_resolutions.injective_horseshoe_step.injective_horseshoe_of

/-! The generic injective horseshoe obligation used for sheaf cohomology. -/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- In an abelian category with enough injectives, every short exact sequence has
compatible injective resolutions whose terms form split short exact sequences. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.compatible_injective_resolutions.c"]
theorem exists_injective_horseshoe
    (C : Type u) [Category.{v} C] [Abelian C] [EnoughInjectives C]
    (S : ShortComplex C) (hS : S.ShortExact) :
    ∃ (I₁ : InjectiveResolution S.X₁) (I₂ : InjectiveResolution S.X₂)
      (I₃ : InjectiveResolution S.X₃) (f : I₁.Hom I₂ S.f) (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting) := by
  let I₁ := InjectiveResolution.of S.X₁
  let I₃ := InjectiveResolution.of S.X₃
  obtain ⟨I₂, f, g, w, hsplit⟩ := injectiveHorseshoeOf C S hS I₁ I₃
  exact ⟨I₁, I₂, I₃, f, g, w, hsplit⟩

end HodgeAtoms

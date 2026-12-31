module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import TauCeti.CategoryTheory.Abelian.Injective.Horseshoe

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Let `C` be an abelian category with enough injectives, and let `S` be a short exact
sequence in `C`. Given injective resolutions `I₁` of `S.X₁` and `I₃` of `S.X₃`, the injective
horseshoe construction produces an injective resolution `I₂` of the middle term `S.X₂`, together
with cochain maps `f : I₁ ⟶ I₂` and `g : I₂ ⟶ I₃` lifting `S.f` and `S.g` such that `f ≫ g = 0`
and the degreewise short complexes split. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.right_derived_connecting_morphism.compatible_injective_resolutions.injective_horseshoe_step.injective_horseshoe_of"]
theorem injectiveHorseshoeOf
    (C : Type u) [Category.{v} C] [Abelian C] [EnoughInjectives C]
    (S : ShortComplex C) (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    ∃ (I₂ : InjectiveResolution S.X₂) (f : I₁.Hom I₂ S.f) (g : I₂.Hom I₃ S.g)
      (w : f.hom ≫ g.hom = 0),
      ∀ n : ℕ, Nonempty (((ShortComplex.mk f.hom g.hom w).map
        (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting) := by
  let I₂ := I₁.horseshoe I₃ hS
  let f : I₁.Hom I₂ S.f :=
    ⟨I₁.horseshoeInl I₃ hS, by
      simpa only [HomologicalComplex.comp_f, I₂] using
        congrArg (fun φ => φ.f 0) (I₁.ι_comp_horseshoeInl I₃ hS)⟩
  let g : I₂.Hom I₃ S.g :=
    ⟨I₁.horseshoeSnd I₃ hS, by
      simpa only [HomologicalComplex.comp_f, I₂] using
        congrArg (fun φ => φ.f 0) (I₁.horseshoeι_comp_horseshoeSnd I₃ hS)⟩
  refine ⟨I₂, f, g, ?_, ?_⟩
  · change I₁.horseshoeInl I₃ hS ≫ I₁.horseshoeSnd I₃ hS = 0
    exact I₁.horseshoeInl_comp_horseshoeSnd I₃ hS
  · intro n
    change Nonempty (((I₁.horseshoeShortComplex I₃ hS).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting)
    exact ⟨I₁.horseshoeSplitting I₃ hS n⟩

end HodgeAtoms

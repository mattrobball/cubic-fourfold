module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

public section

namespace HodgeAtoms.Stack

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- The module inverse image along a geometric morphism whose inverse image on
sheaves of sets is faithful is faithful. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative.module_inverse_image_faithful"]
theorem relativeCotangentAugmentation_moduleInverseImageFaithful
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (hf : f.L.Faithful)
    (A : Sheaf J CommRingCat.{w}) :
    (Sheaf.moduleInverseImage f A).Faithful := by
  refine ⟨?_⟩
  intro M N h₁ h₂ heq
  have hdesc : ∀ (h : M ⟶ N),
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).map
          ((Sheaf.moduleInverseImage f A).map h) =
        f.L.map
          ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).map h) := by
    intro h
    ext W x
    rfl
  have hTL : (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).map h₁ =
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).map h₂ := by
    apply hf.map_injective
    rw [← hdesc h₁, ← hdesc h₂]
    exact congrArg _ heq
  exact Functor.Faithful.map_injective hTL

end HodgeAtoms.Stack

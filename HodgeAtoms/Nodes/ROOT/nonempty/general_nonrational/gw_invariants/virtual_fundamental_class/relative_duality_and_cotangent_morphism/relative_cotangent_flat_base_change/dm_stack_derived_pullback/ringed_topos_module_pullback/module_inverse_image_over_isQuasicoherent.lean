module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_isFinitePresentation

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Slice transport of quasi-coherence along a module inverse image: a presentation
of the restriction of `M` over `X` pulls back, over a target chart `Y` mapping to the
inverse image of `X`, to a presentation of the restriction of the module inverse image.
This is the quasi-coherent analogue of `module_inverse_image_over_isFinitePresentation`,
without the finiteness clause. -/
@[blueprint "module_inverse_image_over_isQuasicoherent"]
theorem moduleInverseImage_over_isQuasicoherent
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (P : (M.over X).Presentation) :
    Nonempty (((moduleInverseImage f R).obj M).over Y).Presentation := by
  obtain ⟨P', -⟩ := moduleInverseImage_over_presentation f R M p P
  exact ⟨P'⟩

end CategoryTheory.Sheaf

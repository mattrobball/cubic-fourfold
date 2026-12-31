module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.CategoryTheory.Sites.SheafComposeColimits
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison
import StacksFrontier.CategoryTheory.Sites.SliceTopos.RelocalizationSheafTopoi
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.addCommGrp_forget_preservesSheafification

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_map_transport_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_map_transport_cokernel
public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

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

/-- Transport of morphisms between restrictions along a section `p`: there is an
operation on morphisms between slice restrictions of global module sheaves which
is compatible with identities, composition and zero morphisms, and which carries
a cokernel diagram in the source slice to a cokernel diagram in the target
slice. -/
@[blueprint "module_inverse_image_over_map_transport"]
theorem moduleInverseImage_over_mapTransport
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    ∃ T : ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)},
        (M₁.over X ⟶ M₂.over X) →
        (((moduleInverseImage f R).obj M₁).over Y ⟶
          ((moduleInverseImage f R).obj M₂).over Y),
      (∀ {M : SheafOfModules.{w} (ringCatSheaf R)}, T (𝟙 (M.over X)) = 𝟙 _) ∧
      (∀ {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
        (α : M₁.over X ⟶ M₂.over X) (β : M₂.over X ⟶ M₃.over X),
        T (α ≫ β) = T α ≫ T β) ∧
      (∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)},
        T (0 : M₁.over X ⟶ M₂.over X) = 0) ∧
      (∀ {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
        (α₁ : M₁.over X ⟶ M₂.over X) (α₂ : M₂.over X ⟶ M₃.over X)
        (h0 : α₁ ≫ α₂ = 0)
        (hcol : IsColimit (CokernelCofork.ofπ α₂ h0)),
        ∃ h0' : T α₁ ≫ T α₂ = 0,
          Nonempty (IsColimit (CokernelCofork.ofπ (T α₂) h0'))) := by
  refine ⟨fun α => overTransportMap f R p α, ?_, ?_, ?_, ?_⟩
  · exact (moduleInverseImage_over_mapTransport_exists f R p).1
  · exact (moduleInverseImage_over_mapTransport_exists f R p).2.1
  · exact (moduleInverseImage_over_mapTransport_exists f R p).2.2
  · intro M₁ M₂ M₃ α₁ α₂ h0 hcol
    exact moduleInverseImage_over_mapTransport_cokernel f R p α₁ α₂ h0 hcol

end CategoryTheory.Sheaf

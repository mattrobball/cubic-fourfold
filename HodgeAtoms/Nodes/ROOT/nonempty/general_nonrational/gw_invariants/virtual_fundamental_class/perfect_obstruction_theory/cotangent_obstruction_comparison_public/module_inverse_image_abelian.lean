module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

import StacksFrontier.CategoryTheory.Sites.Topos.AbelianPushforwardGlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Forgetting scalars after inverse image agrees with taking the inverse image of
the underlying abelian sheaf. The comparison is the identity on underlying sets. -/
@[blueprint "HodgeAtoms.Stack.moduleInverseImage_abelianComparison"]
theorem moduleInverseImage_abelianComparison
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) :
    let g : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
      ⟨f.R, f.L, f.adj, f.preservesFiniteLimits⟩
    let L := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      Stacks.CategoryTheory.Sites.abelianInverseImage g
    let U := SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R))
    ∃ e : L ≅ moduleInverseImage f R ⋙ U, ∀ M,
      (sheafCompose K (forget AddCommGrpCat.{w})).map (e.hom.app M) = 𝟙 _ := by
  intro g L U
  have : (Stacks.CategoryTheory.Sites.abelianInverseImage g).Additive :=
    (Stacks.CategoryTheory.Sites.abelianInverseImage g).additive_of_preserves_binary_products
  have : Limits.PreservesFiniteLimits (moduleInverseImage f R) :=
    (moduleInverseImage_exact f R).1
  have : (moduleInverseImage f R).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : (moduleInverseImage f R).Additive :=
    (moduleInverseImage f R).additive_of_preserves_binary_products
  let ev (V : Dᵒᵖ) := sheafToPresheaf K AddCommGrpCat.{w} ⋙
    (CategoryTheory.evaluation Dᵒᵖ AddCommGrpCat.{w}).obj V
  let β (V : Dᵒᵖ) :
      (L ⋙ ev V) ⋙ forget AddCommGrpCat ≅
        ((moduleInverseImage f R ⋙ U) ⋙ ev V) ⋙ forget AddCommGrpCat :=
    Iso.refl _
  let i (M : SheafOfModules.{w} (ringCatSheaf R)) :
      L.obj M ≅ U.obj ((moduleInverseImage f R).obj M) := by
    refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun V =>
      AddEquiv.toAddCommGrpIso
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := Stacks.AddCommGrpCat.map_add_of_natIso
            (L ⋙ ev V) ((moduleInverseImage f R ⋙ U) ⋙ ev V) (β V) M }) ?_)
    intro V W h
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  refine ⟨NatIso.ofComponents i ?_, fun M => ?_⟩
  · intro M N h
    ext V x
    rfl
  · ext V x
    rfl

end HodgeAtoms.Stack

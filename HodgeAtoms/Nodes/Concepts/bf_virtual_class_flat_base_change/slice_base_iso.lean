module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Whiskering
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The base comparison of a morphism of Grothendieck constructions over a slice extension
induces an isomorphism between the composite forgetful functor to the base scheme and the
forgetful functor from the Grothendieck construction of the source stack. -/
theorem exists_slice_base_iso {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {E : StackInGroupoids.{0}} (π : E.toSchPseudofunctor ⟶ sliceExtension F)
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} (Pseudofunctor.CoGrothendieck F))ᵒᵖ)
      Cat}
    (M : E.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck)
    (hm : M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F) :
    Nonempty (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor) := by
  let W : Pseudofunctor.CoGrothendieck F ⥤ Scheme.{0} :=
    Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  let H : Pseudofunctor.CoGrothendieck E.toSchPseudofunctor ⥤
      Pseudofunctor.CoGrothendieck F :=
    Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F
  have hHW : H ⋙ W ≅ Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor := by
    refine NatIso.ofComponents
      (fun z => eqToIso ((Pseudofunctor.CoGrothendieck.map π).obj z).fiber.2) ?_
    intro z z' f
    have hbase := HodgeAtoms.sliceExtensionTotalComparison_map_base_left_map π f
    have hmap : (H ⋙ W).map f =
        eqToHom ((Pseudofunctor.CoGrothendieck.map π).obj z).fiber.2 ≫
          f.base ≫
          eqToHom ((Pseudofunctor.CoGrothendieck.map π).obj z').fiber.2.symm :=
      hbase
    rw [hmap]
    change (eqToHom ((Pseudofunctor.CoGrothendieck.map π).obj z).fiber.2 ≫
          f.base ≫
          eqToHom ((Pseudofunctor.CoGrothendieck.map π).obj z').fiber.2.symm) ≫
        eqToHom ((Pseudofunctor.CoGrothendieck.map π).obj z').fiber.2 =
      eqToHom ((Pseudofunctor.CoGrothendieck.map π).obj z).fiber.2 ≫ f.base
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let e0 : (M ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down) ⋙ W ≅
      M ⋙ (Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ⋙ W) :=
    Functor.associator M
      (Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down) W ≪≫
      Functor.isoWhiskerLeft M
        (Functor.associator (Pseudofunctor.CoGrothendieck.forget Pic) AsSmall.down W)
  exact ⟨e0.symm ≪≫ Functor.isoWhiskerRight hm W ≪≫ hHW⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid
import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)

universe u v w z

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A marked total diagram into a groupoid-valued slice presentation
induces a morphism to the slice extension. Its comparison with the
input diagram realizes the given marking on every underlying test. -/
@[blueprint "stack_map_from_slice_test_diagram"]
theorem stackMapFromSliceTestDiagram {C : Type u} [Category.{v} C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w,z})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, max u v z}}
    (W : X.CoGrothendieck ⥤ F.CoGrothendieck) (baseMark : W ⋙ totalProj F ≅ forget X) :
    ∃ p : X ⟶ sliceExtension F, ∃ e : map p ⋙ sliceExtensionTotalComparison F ≅ W,
      ∀ x, (totalProj F).map (e.hom.app x) ≫ baseMark.hom.app x =
        (sliceExtensionTotalComparisonProjection F).hom.app ((map p).obj x) := by
  let c := sliceExtensionTotalComparison F
  let π := totalProj F
  let Z := sliceExtension F
  let J := sliceExtensionTotalComparisonProjection F
  let : c.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  let V := W ⋙ c.asEquivalence.inverse
  let ε : V ⋙ c ≅ W := Functor.isoWhiskerLeft W c.asEquivalence.counitIso ≪≫ W.rightUnitor
  let k : V ⋙ forget Z ≅ forget X :=
    (Functor.isoWhiskerLeft V J).symm ≪≫ Functor.isoWhiskerRight ε π ≪≫ baseMark
  obtain ⟨p,i,hi⟩ := strongTrans_of_fibredFunctor (H := Z) (fun U => sliceExtension_isGroupoid hF U.unop) V k
  let e := Functor.isoWhiskerRight i c ≪≫ ε
  refine ⟨p,e,?_⟩
  intro x
  let u := i.hom.app x
  let v := (forget Z).map u
  let j := J.app (V.obj x)
  let a := J.hom.app ((map p).obj x)
  let b := π.map (ε.hom.app x) ≫ baseMark.hom.app x
  have comm : π.map (c.map u) ≫ j.hom = a ≫ v := J.hom.naturality u
  have norm : v ≫ j.inv ≫ b = 𝟙 x.base := by
    simpa only [k, v, j, u, b, Z, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.assoc] using! hi x
  change π.map (c.map u ≫ ε.hom.app x) ≫ baseMark.hom.app x = a
  rw [π.map_comp, Category.assoc]
  change π.map (c.map u) ≫ b = a
  calc
    _ = (π.map (c.map u) ≫ j.hom) ≫ j.inv ≫ b := by simp [Category.assoc]
    _ = (a ≫ v) ≫ j.inv ≫ b := by rw [comm]
    _ = a := by rw [Category.assoc, norm]; exact Category.comp_id a

end HodgeAtoms.Stack

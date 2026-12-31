module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

variable {T : Type*} [Category* T]
  {F G : LocallyDiscrete Tᵒᵖ ⥤ᵖ Cat} {α β : F ⟶ G}
  (σ : α ≅ β)


set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_modification_total_naturality"]
theorem totalModificationComponent_naturality {a b : F.CoGrothendieck} (f : a ⟶ b) :
    (map α).map f ≫ (totalModificationComponent σ b).hom =
      (totalModificationComponent σ a).hom ≫ (map β).map f := by
  let k := f.base.op.toLoc
  let m₁ := (σ.hom.as.app ⟨op a.base⟩).toNatTrans
  let m₂ := (σ.hom.as.app ⟨op b.base⟩).toNatTrans
  have hcoh :
      (α.naturality k).hom.toNatTrans.app b.fiber ≫
          (G.map k).toFunctor.map (m₂.app b.fiber) =
        m₁.app ((F.map k).toFunctor.obj b.fiber) ≫
          (β.naturality k).hom.toNatTrans.app b.fiber := by
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] using
      (congrArg (fun t => t.toNatTrans.app b.fiber) (σ.hom.as.naturality k)).symm
  have hmap :
      (α.app ⟨op a.base⟩).toFunctor.map f.fiber ≫
          (α.naturality k).hom.toNatTrans.app b.fiber ≫
          (G.map k).toFunctor.map (m₂.app b.fiber) =
        m₁.app a.fiber ≫ (β.app ⟨op a.base⟩).toFunctor.map f.fiber ≫
          (β.naturality k).hom.toNatTrans.app b.fiber := by
    rw [hcoh, ← Category.assoc, m₁.naturality, Category.assoc]
  let bα := (α.app ⟨op b.base⟩).toFunctor.obj b.fiber
  let bβ := (β.app ⟨op b.base⟩).toFunctor.obj b.fiber
  let vα := (α.app ⟨op a.base⟩).toFunctor.map f.fiber ≫
    (α.naturality k).hom.toNatTrans.app b.fiber
  let vβ := (β.app ⟨op a.base⟩).toFunctor.map f.fiber ≫
    (β.naturality k).hom.toNatTrans.app b.fiber
  have splitα : (ι G a.base).map vα ≫ cartesianLift bα f.base = (map α).map f :=
    ι_map_comp_cartesianLift f.base vα
  have splitβ : (ι G a.base).map vβ ≫ cartesianLift bβ f.base = (map β).map f :=
    ι_map_comp_cartesianLift f.base vβ
  simp only [totalModificationComponent, Functor.mapIso_hom, Iso.app_hom,
    Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rw [← splitα, ← splitβ]
  change ((ι G a.base).map vα ≫ cartesianLift bα f.base) ≫ (ι G b.base).map (m₂.app b.fiber) =
    (ι G a.base).map (m₁.app a.fiber) ≫ ((ι G a.base).map vβ ≫ cartesianLift bβ f.base)
  rw [Category.assoc, cartesianLift_comp_ι_map f.base (m₂.app b.fiber)]
  simp only [← Category.assoc, ← Functor.map_comp]
  apply congrArg (fun v => (ι G a.base).map v ≫ cartesianLift bβ f.base)
  simpa only [vα, vβ, Category.assoc] using hmap

end HodgeAtoms.Stack

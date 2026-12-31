module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans Bicategory

universe v₁ u₁ v u

namespace HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C]

/-- A modification between maps of stacks is natural on total categories: its components, placed in
the fibres, commute with the maps induced on every arrow. -/
theorem coGrothendieck_map_modification_naturality
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}} (S T : F ⟶ G) (α : S ⟶ T)
    {x y : F.CoGrothendieck} (k : x ⟶ y) :
    (CategoryTheory.Pseudofunctor.CoGrothendieck.map S).map k ≫
        (ι G y.base).map ((α.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) =
      (ι G x.base).map ((α.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) ≫
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map T).map k := by
  have lift : ∀ (β : F ⟶ G),
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map k =
        (ι G x.base).map ((β.app ⟨op x.base⟩).toFunctor.map k.fiber ≫
          (β.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
          cartesianLift ((β.app ⟨op y.base⟩).toFunctor.obj y.fiber) k.base := by
    intro β
    have a : (CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map
          (cartesianLift y.fiber k.base) =
        (ι G x.base).map ((β.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
          cartesianLift ((β.app ⟨op y.base⟩).toFunctor.obj y.fiber) k.base := by
      refine Eq.trans ?_ (ι_map_comp_cartesianLift (G := G) k.base _).symm
      fapply Pseudofunctor.CoGrothendieck.Hom.ext
      · rfl
      · change (β.app ⟨op x.base⟩).toFunctor.map (𝟙 _) ≫
            (β.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber =
          (β.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    refine (congrArg (fun q => (CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map q)
      (eq_ι_map_comp_cartesianLift k)).trans ?_
    refine ((CategoryTheory.Pseudofunctor.CoGrothendieck.map β).map_comp _ _).trans ?_
    erw [coGrothendieckMap_map_ι β x.base k.fiber, a]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
  have md : (S.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber ≫
        (G.map k.base.op.toLoc).toFunctor.map ((α.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) =
      (α.as.app ⟨op x.base⟩).toNatTrans.app ((F.map k.base.op.toLoc).toFunctor.obj y.fiber) ≫
        (T.naturality k.base.op.toLoc).hom.toNatTrans.app y.fiber := by
    have := congrArg (fun t => t.toNatTrans.app y.fiber) (α.as.naturality k.base.op.toLoc)
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] using this.symm
  have vert : ∀ {a b : G.obj ⟨op x.base⟩} (p : a ⟶ b)
      {c : G.obj ⟨op y.base⟩} (q : b ⟶ (G.map k.base.op.toLoc).toFunctor.obj c),
      (ι G x.base).map p ≫ (ι G x.base).map q ≫ cartesianLift c k.base =
        (ι G x.base).map (p ≫ q) ≫ cartesianLift c k.base := fun p _ q =>
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun r => r ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm)
  refine (congrArg (fun q => q ≫ _) (lift S)).trans
    (Eq.trans ?_ (congrArg (fun q => _ ≫ q) (lift T)).symm)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun q => _ ≫ q) (cartesianLift_comp_ι_map k.base _)).trans ?_
  refine (vert _ _).trans (Eq.trans ?_ (vert _ _).symm)
  refine congrArg (fun q => (ι G x.base).map q ≫ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (fun q => _ ≫ q) md).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (fun q => q ≫ _)
    ((α.as.app ⟨op x.base⟩).toNatTrans.naturality k.fiber)

end HodgeAtoms.Stack

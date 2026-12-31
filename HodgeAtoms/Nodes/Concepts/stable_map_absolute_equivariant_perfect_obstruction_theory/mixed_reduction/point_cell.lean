module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem faithfulPointCellLift {K U M : StackInGroupoids.{0}} (a b : K.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (π : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (l : a ≫ π ≅ b ≫ π)
    (hπ : ∀ V, (π.app V).toFunctor.Faithful)
    (hl : ∀ V (x : K.toSchPseudofunctor.obj V),
      ∃ f : (a.app V).toFunctor.obj x ⟶ (b.app V).toFunctor.obj x,
        (π.app V).toFunctor.map f = cellAt l.hom V x) :
    ∃ t : a ≅ b, Bicategory.whiskerRightIso t π = l := by
  choose u hu using hl
  let c : ∀ X, a.app X ⟶ b.app X := fun X =>
    Cat.Hom₂.ofNatTrans
    { app := fun x => u X x
      naturality := fun x y f => (π.app X).toFunctor.map_injective (by
        have h := (l.hom.as.app X).toNatTrans.naturality f
        exact (Functor.map_comp _ _ _).trans
          ((congrArg (fun t => _ ≫ t) (hu X _)).trans
            (h.trans ((congrArg (fun t => t ≫ _) (hu X _).symm).trans
              (Functor.map_comp _ _ _).symm)))) }
  have hc : ∀ X x, (π.app X).toFunctor.map ((c X).toNatTrans.app x) = (l.hom.as.app X).toNatTrans.app x :=
    fun X x => hu X x
  suffices ∃ η : a ⟶ b, ∀ X x, cellAt η X x = (c X).toNatTrans.app x by
    obtain ⟨η, hη⟩ := this
    refine ⟨asIso η, Iso.ext ?_⟩
    ext V x
    exact (congrArg (π.app V).toFunctor.map (hη V x)).trans (hc V x)
  refine ⟨⟨{ app := c, naturality := fun {X Y} f => ?_ }⟩, fun _ _ => rfl⟩
  apply Cat.Hom₂.ext
  ext x
  have goal : (c Y).toNatTrans.app ((K.toSchPseudofunctor.map f).toFunctor.obj x) ≫
      (b.naturality f).hom.toNatTrans.app x =
      (a.naturality f).hom.toNatTrans.app x ≫
        (U.toSchPseudofunctor.map f).toFunctor.map ((c X).toNatTrans.app x) := by
    apply (π.app Y).toFunctor.map_injective
    have hE : (π.app Y).toFunctor.map ((c Y).toNatTrans.app ((K.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
        (π.app Y).toFunctor.map ((b.naturality f).hom.toNatTrans.app x) ≫
          (π.naturality f).hom.toNatTrans.app ((b.app X).toFunctor.obj x) =
        ((π.app Y).toFunctor.map ((a.naturality f).hom.toNatTrans.app x) ≫
          (π.naturality f).hom.toNatTrans.app ((a.app X).toFunctor.obj x)) ≫
          (M.toSchPseudofunctor.map f).toFunctor.map ((π.app X).toFunctor.map ((c X).toNatTrans.app x)) :=
      ((congrArg (fun t => t ≫ _) (hc Y _)).trans
        (congrArg (fun t => _ ≫ t) (Pseudofunctor.StrongTrans.comp_naturality_hom_app b π f x)).symm).trans
        ((modification_naturality_app l.hom.as f x).trans
          ((congrArg (fun t => t ≫ _) (Pseudofunctor.StrongTrans.comp_naturality_hom_app a π f x)).trans
            (congrArg (fun t => _ ≫ (M.toSchPseudofunctor.map f).toFunctor.map t) (hc X x)).symm))
    have hk := (π.naturality f).hom.toNatTrans.naturality ((c X).toNatTrans.app x)
    have hi : IsIso ((π.naturality f).hom.toNatTrans.app ((b.app X).toFunctor.obj x)) :=
      ⟨(π.naturality f).inv.toNatTrans.app _,
        (Cat.Hom.toNatIso (π.naturality f)).hom_inv_id_app _,
        (Cat.Hom.toNatIso (π.naturality f)).inv_hom_id_app _⟩
    rw [Functor.map_comp, Functor.map_comp]
    apply (cancel_mono ((π.naturality f).hom.toNatTrans.app ((b.app X).toFunctor.obj x))).mp
    rw [Category.assoc, Category.assoc, hE, Category.assoc]
    exact congrArg (_ ≫ ·) hk.symm
  exact goal


end HodgeAtoms.Stack

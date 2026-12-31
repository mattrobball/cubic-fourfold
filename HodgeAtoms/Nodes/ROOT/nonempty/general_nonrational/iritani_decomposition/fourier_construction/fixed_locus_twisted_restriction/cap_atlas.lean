module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_atlas
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
public section
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms


variable {S : Scheme.{0}} {H : Grp (Over S)} {X : FppfSliceStack S}
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action
local notation "M" => Pseudofunctor.CoGrothendieck.map
variable {Y Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}

/-- One vertical comparison on the split atlas intertwines both ordinary
maps and the vertical labels. -/
theorem bigJFixed_cap_atlas {p q : A ⟶ (π).comp ((D).comp Y)} (e : p ≅ q) :
    let J := bigJFixed_label_atlas p
    let K := bigJFixed_label_atlas q
    ∃ i : ∀ x, J.obj x ≅ K.obj x,
      (∀ x, (i x).hom.base = 𝟙 x.base.left) ∧
      (∀ x y (f : x ⟶ y), J.map f ≫ (i y).hom = (i x).hom ≫ K.map f) ∧
      ∀ x g, bigJFixed_label_loop x.base x.fiber g p ≫ (i x).hom =
        (i x).hom ≫ bigJFixed_label_loop x.base x.fiber g q := by
  intro J K
  let v := fun x : X.val.CoGrothendieck => (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op x.base)
  let d := fun x => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨v x⟩)).app x.fiber
  let I := fun x : X.val.CoGrothendieck => Pseudofunctor.CoGrothendieck.ι Y x.base.left
  have natural (x y : X.val.CoGrothendieck) (f : v y ⟶ v x)
      (a : x.fiber ⟶ (X.val.map f.base.toLoc).toFunctor.obj y.fiber) :
      ((p.app ⟨v x⟩).toFunctor.map a ≫ (p.naturality f.toLoc).hom.toNatTrans.app y.fiber) ≫
        (Y.map f.base.unop.left.op.toLoc).toFunctor.map (d y).hom =
      (d x).hom ≫ (q.app ⟨v x⟩).toFunctor.map a ≫ (q.naturality f.toLoc).hom.toNatTrans.app y.fiber := by
    have hm := congrArg (fun m => m.toNatTrans.app y.fiber) (e.hom.as.naturality f.toLoc)
    have hn := (e.hom.as.app ⟨v x⟩).toNatTrans.naturality a
    have hi (z) : (d z).hom = (e.hom.as.app ⟨v z⟩).toNatTrans.app z.fiber := by
      dsimp only [d]
      erw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [hi,hi]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hm.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))
  refine ⟨fun x => (I x).mapIso (d x),fun x => rfl,?_,?_⟩
  · intro x y f
    refine (comp_ι_map_eq _ _).trans (Eq.trans ?_ (ι_map_comp_eq _ _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (natural x y ((yonedaGrp.obj H).singleObjSection.toFunctor.map f.base.op)
      f.fiber).trans (Category.comp_id _).symm
  · intro x g
    have hl (a : A ⟶ (π).comp ((D).comp Y)) : bigJFixed_label_loop x.base x.fiber g a =
        (⟨𝟙 _, (a.app ⟨v x⟩).toFunctor.map ((X.val.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) ≫
          (a.naturality (show v x ⟶ v x from ⟨𝟙 _,g⟩).toLoc).hom.toNatTrans.app x.fiber⟩ :
            (bigJFixed_label_atlas a).obj x ⟶ (bigJFixed_label_atlas a).obj x) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (bigJFixed_label_base _ _ _ _) ?_
      have hf := bigJFixed_label_fiber x.base x.fiber g a
      exact eq_of_heq (hf.trans (comp_eqToHom_heq _ _).symm)
    rw [hl p, hl q]
    refine (comp_ι_map_eq _ _).trans (Eq.trans ?_ (ι_map_comp_eq _ _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    have hn := natural x x ⟨𝟙 _,g⟩ ((X.val.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber)
    exact hn.trans (Category.comp_id _).symm

end HodgeAtoms

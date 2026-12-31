module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPushExt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
import all HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp

public noncomputable section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal
universe w u v t
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (j : V ⟶ U)
    [∀ X : Over U, HasWeakSheafify ((J.over U).over X) (Type w)]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective (Type w)]
    [∀ X : Over V, HasWeakSheafify ((J.over V).over X) (Type w)]
    [∀ X : Over V, ((J.over V).over X).WEqualsLocallyBijective (Type w)]
    {A B : Sheaf (J.over U) AddCommGrpCat.{w}} {d : A ⟶ B}
    {A' B' : Sheaf (J.over V) AddCommGrpCat.{w}} {d' : A' ⟶ B'}

theorem transposedLiftIso {K : Type*} [Category* K]
    (P : K ⥤ (abelianQuotientStack (J.over V) A' B' d').CoGrothendieck)
    (Q : K ⥤ (abelianQuotientStack (J.over U) A B d).CoGrothendieck)
    (τ : abelianQuotientStack (J.over V) A' B' d' ⟶
      (Over.map j).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) A B d))
    (β : ∀ x, (Q.obj x).base ≅ (Over.map j).obj (P.obj x).base)
    (hb : ∀ {x y} (a : x ⟶ y), (Over.map j).map (P.map a).base ≫ (β y).inv =
      (β x).inv ≫ (Q.map a).base)
    (t : ∀ x, ((map τ).obj (P.obj x)).fiber ≅
      ((abelianQuotientStack (J.over U) A B d).map
        (β x).inv.op.toLoc).toFunctor.obj (Q.obj x).fiber)
    (gen : ∀ x (W : Over (P.obj x).base), (P.obj x).fiber.torsor.sheaf.obj.obj (op W) →
      ((map τ).obj (P.obj x)).fiber.torsor.sheaf.obj.obj
        (op ((overMapSliceForward j (P.obj x).base).obj W)))
    (hg : ∀ {x y} (a : x ⟶ y) (W : Over (P.obj x).base)
      (p : (P.obj x).fiber.torsor.sheaf.obj.obj (op W)),
      ((map τ).map (P.map a)).fiber.toIso.hom.hom.hom.app
        (op ((overMapSliceForward j (P.obj x).base).obj W)) (gen x W p) =
      gen y ((Over.map (P.map a).base).obj W) ((P.map a).fiber.toIso.hom.hom.hom.app (op W) p))
    (ht :
      let b := fun x W p => (t x).hom.toIso.hom.hom.hom.app
        (op ((overMapSliceForward j (P.obj x).base).obj W)) (gen x W p)
      ∀ {x y} (a : x ⟶ y) (W : Over (P.obj x).base)
        (p : (P.obj x).fiber.torsor.sheaf.obj.obj (op W)),
        HEq (b y ((Over.map (P.map a).base).obj W)
          ((P.map a).fiber.toIso.hom.hom.hom.app (op W) p))
          ((Q.map a).fiber.toIso.hom.hom.hom.app
            (op (Over.mk ((Over.map j).map W.hom ≫ (β x).inv))) (b x W p))) :
    ∃ κ : Q ≅ P ⋙ map τ ⋙ coGrothendieckPrecomp (Over.map j)
      (abelianQuotientStack (J.over U) A B d),
      ∀ x, (κ.hom.app x).base = (β x).hom := by
  let L := P ⋙ map τ ⋙ coGrothendieckPrecomp (Over.map j)
    (abelianQuotientStack (J.over U) A B d)
  let u (x) : L.obj x ⟶ Q.obj x :=
    Pseudofunctor.CoGrothendieck.Hom.mk (β x).inv (t x).hom
  have hi (x) : IsIso (u x) :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
      _ (Iso.isIso_inv (β x)) (Iso.isIso_hom (t x))
  have hn {x y} (a : x ⟶ y) : L.map a ≫ u y = u x ≫ Q.map a := by
    refine transposedTotalSection_ext J j (P.obj x).base ((map τ).obj (P.obj x)).fiber
      _ _ (hb a) (P.obj x).fiber (gen x) ?_
    intro W p
    let W₀ := (overMapSliceForward j (P.obj x).base).obj W
    refine (quotientTotalSection_comp (L.map a) (u y) W₀ (gen x W p)).trans
      (HEq.trans ?_ (quotientTotalSection_comp (u x) (Q.map a) W₀ (gen x W p)).symm)
    exact HEq.trans (heq_of_eq (congrArg
      ((t y).hom.toIso.hom.hom.hom.app (op ((overMapSliceForward j (P.obj y).base).obj
        ((Over.map (P.map a).base).obj W)))) (hg a W p))) (ht a W p)
  let e : L ≅ Q := NatIso.ofComponents (fun x => asIso (u x)) (fun _ => hn _)
  refine ⟨e.symm, fun x => ?_⟩
  apply (cancel_mono (β x).inv).mp
  exact (congrArg (fun f => f.base) (e.inv_hom_id_app x)).trans (β x).hom_inv_id.symm

end
end HodgeAtoms.Stack.CotangentLocal

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback_push_naturality
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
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

theorem mapCompositionFiber {D : Type u} [Category.{v} D]
    {F G H : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{w,t}} (a : F ⟶ G) (b : G ⟶ H)
    {x y : F.CoGrothendieck} (f : x ⟶ y) :
    ((map (a ≫ b)).map f).fiber = ((map b).map ((map a).map f)).fiber := by
  simp
  rfl

theorem restrictedTotalSectionMap
    {x y : ((Over.map j).op.toPseudofunctor.comp
      (abelianQuotientStack (J.over U) A B d)).CoGrothendieck} (f : x ⟶ y)
    (W : Over x.base)
    (p : ((map (abelianQuotientStackOverMapRestriction J j A B d)).obj x).fiber.torsor.sheaf.obj.obj (op W)) :
    let e := fun z : ((Over.map j).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) A B d)).CoGrothendieck =>
      eqToHom (show ((map (abelianQuotientStackOverMapRestriction J j A B d)).obj z).fiber =
        (overmapFunctor J j A B d z.base).obj z.fiber from
        congrArg (fun F => F.obj z.fiber)
        (abelianQuotientStackOverMapRestriction_app_toFunctor J j A B d z.base))
    f.fiber.toIso.hom.hom.hom.app (op ((overMapSliceForward j x.base).obj W))
      (overmapSection J j A B d x.base x.fiber W ((e x).toIso.hom.hom.hom.app (op W) p)) =
    overmapSection J j A B d y.base y.fiber ((Over.map f.base).obj W)
      ((e y).toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
        (((map (abelianQuotientStackOverMapRestriction J j A B d)).map f).fiber.toIso.hom.hom.hom.app
          (op W) p)) := by
  rfl

theorem overmapGeneratorExtension (T : Over V)
    (X Y : sliceQuotientObjects (J.over U) A B d ((Over.map j).obj T))
    {Z : sliceQuotientObjects (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} j).obj A)
      ((J.overMapPullback AddCommGrpCat.{w} j).obj B)
      ((J.overMapPullback AddCommGrpCat.{w} j).map d) T}
    (s : (overmapFunctor J j A B d T).obj X ≅ Z)
    (e : Z ≅ (overmapFunctor J j A B d T).obj Y) :
    ∃ t : X ≅ Y, ∀ (W : Over T) (p : Z.torsor.sheaf.obj.obj (op W)),
      t.hom.toIso.hom.hom.hom.app (op ((overMapSliceForward j T).obj W))
        (overmapSection J j A B d T X W (s.inv.toIso.hom.hom.hom.app (op W) p)) =
      overmapSection J j A B d T Y W (e.hom.toIso.hom.hom.hom.app (op W) p) := by
  let L := overmapFunctor J j A B d T
  haveI : L.IsEquivalence := by
    have h := abelianQuotientStackOverMapRestriction_app_isEquivalence J j A B d T
    rwa [abelianQuotientStackOverMapRestriction_app_toFunctor] at h
  let t := L.preimageIso (s ≪≫ e)
  have ht : L.map t.hom = s.hom ≫ e.hom := L.map_preimage _
  refine ⟨t, ?_⟩
  intro W p
  have q : s.inv ≫ L.map t.hom = e.hom := by rw [ht, Iso.inv_hom_id_assoc]
  exact congrArg (fun k => overmapSection J j A B d T Y W
    (k.toIso.hom.hom.hom.app (op W) p)) q

end
end HodgeAtoms.Stack.CotangentLocal

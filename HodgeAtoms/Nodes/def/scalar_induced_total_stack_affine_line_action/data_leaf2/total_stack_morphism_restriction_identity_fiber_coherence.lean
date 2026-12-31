module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc, uc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

local notation "induced(" T ")" =>
  Pseudofunctor.CoGrothendieck.map
    (Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (ι X T))) α)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_morphism_restriction_identity_fiber_coherence"]
theorem totalStackMorphism_restriction_id_fiber_coherence
    {T : C} (e : (totalStack P).obj ⟨op T⟩)
    (hbase :
      ((totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
        totalStackMapIdHom Q T (induced(T).obj e)).base =
          (induced(T).map (totalStackMapIdHom P T e)).base)
    (htrans :
      (α.naturality (Pseudofunctor.CoGrothendieck.cartesianLift e.base (𝟙 T)).op.toLoc).hom =
        P.map₂ (eqToIso (congrArg (fun k => k.op.toLoc)
          (cart_id T e.base)).symm).inv ▷
            α.app ⟨op ((ι X T).obj ((X.map (𝟙 T).op.toLoc).toFunctor.obj e.base))⟩ ≫
          (α.naturality ((ι X T).map
            ((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).hom.app e.base)).op.toLoc).hom ≫
            α.app ⟨op ((ι X T).obj e.base)⟩ ◁
              Q.map₂ (eqToIso (congrArg (fun k => k.op.toLoc)
                (cart_id T e.base)).symm).hom) :
    ((totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
      totalStackMapIdHom Q T (induced(T).obj e)).fiber =
        (induced(T).map (totalStackMapIdHom P T e)).fiber ≫
          eqToHom (hbase ▸ rfl) := by
  let JP_obj : ∀ (T : C), Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let JQ_obj : ∀ (T : C), Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q) → Q.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let JP_hom : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)},
      (e ⟶ e') → (JP_obj T e ⟶ JP_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let JQ_hom : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)},
      (e ⟶ e') → (JQ_obj T e ⟶ JQ_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let LP : ∀ (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)),
      JP_obj T ((totalStackMap P (𝟙 T)).obj e) ⟶ JP_obj T e :=
    fun e => cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base (𝟙 T))
  let LQ : ∀ (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)),
      JQ_obj T ((totalStackMap Q (𝟙 T)).obj e) ⟶ JQ_obj T e :=
    fun e => cartesianLift (F := Q) e.fiber (cartesianLift (F := X) e.base (𝟙 T))
  have JQ_comp : ∀ {T : C} {a b c : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
      (p : a ⟶ b) (q : b ⟶ c),
      JQ_hom (p ≫ q) = JQ_hom p ≫ JQ_hom q := by
    intro T a b c p q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_comp p.base q.base) ?_
    let pp : Q.obj ⟨op ((ι X T).obj c.base)⟩ := c.fiber
    let qf : Q.obj ⟨op ((ι X T).obj b.base)⟩ := b.fiber
    let r : Q.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (Q.map ((ι X T).map p.base).op.toLoc).toFunctor.obj qf := p.fiber
    let gf : qf ⟶ (Q.map ((ι X T).map q.base).op.toLoc).toFunctor.obj pp := q.fiber
    change ff ≫ (Q.map ((ι X T).map p.base).op.toLoc).toFunctor.map gf ≫
        ((Q.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map p.base).op.toLoc).inv ≫
          Q.map₂ (eqToHom (congrArg (fun u : (ι X T).obj a.base ⟶ (ι X T).obj c.base => u.op.toLoc)
            ((ι X T).map_comp p.base q.base).symm))).toNatTrans.app pp =
      (ff ≫ (Q.map ((ι X T).map p.base).op.toLoc).toFunctor.map gf ≫
        (Q.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map p.base).op.toLoc).inv.toNatTrans.app pp) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have JP_idHom : ∀ (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)),
      JP_hom (totalStackMapIdHom P T e) = LP e := by
    intro e
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_id T e.base).symm ?_
    change pbEq (cart_id T e.base) e.fiber = 𝟙 _ ≫ eqToHom _
    simp only [Category.id_comp]
  have JQ_idHom : ∀ (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)),
      JQ_hom (totalStackMapIdHom Q T e) = LQ e := by
    intro e
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_id T e.base).symm ?_
    change pbEq (cart_id T e.base) e.fiber = 𝟙 _ ≫ eqToHom _
    simp only [Category.id_comp]
  have J_induced : ∀ {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (k : e ⟶ e'),
      JQ_hom (induced(T).map k) =
        (Pseudofunctor.CoGrothendieck.map α).map (JP_hom k) := by
    intro e e' k
    rfl
  have J_app : JQ_hom (totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
      LQ (induced(T).obj e) =
        (Pseudofunctor.CoGrothendieck.map α).map (LP e) :=
    totalStackMorphism_restriction_app_lift α (𝟙 T) e
  have J_H : JQ_hom ((totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
      totalStackMapIdHom Q T (induced(T).obj e)) =
        JQ_hom (induced(T).map (totalStackMapIdHom P T e)) := by
    rw [JQ_comp, JQ_idHom (induced(T).obj e), J_app, J_induced, JP_idHom e]
  have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr J_H
  change ((totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
      totalStackMapIdHom Q T (induced(T).obj e)).fiber =
        (induced(T).map (totalStackMapIdHom P T e)).fiber ≫
          eqToHom (hbase ▸ rfl) at hfiber
  exact hfiber

end HodgeAtoms.Stack

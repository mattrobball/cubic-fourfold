module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdHom

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

/-- For each `S`, the arrows `totalStackMapIdHom P S e` are the components of the
forward identity comparison and are natural in `e`. -/
@[blueprint "total_stack_comparison_id_natural"]
theorem totalStack_comparison_id_natural :
    ∀ (S : C) {e e' : Fibre(S)} (k : e ⟶ e'), (totalStackMap P (𝟙 S)).map k ≫ totalStackMapIdHom P S e' = totalStackMapIdHom P S e ≫ k := by
  intro S e e' k
  let J_obj : Fibre(S) → P.CoGrothendieck := fun e => ⟨(ι X S).obj e.base, e.fiber⟩
  let J_hom {e e' : Fibre(S)} (k : e ⟶ e') : J_obj e ⟶ J_obj e' :=
    ⟨(ι X S).map k.base, k.fiber⟩
  let L_P (g : S ⟶ S) (e : Fibre(S)) :
      J_obj ((totalStackMap P g).obj e) ⟶ J_obj e :=
    cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
  have J_comp {a b c : Fibre(S)} (f : a ⟶ b) (g : b ⟶ c) :
      J_hom (f ≫ g) = J_hom f ≫ J_hom g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X S).map_comp f.base g.base) ?_
    let p : P.obj ⟨op ((ι X S).obj c.base)⟩ := c.fiber
    let q : P.obj ⟨op ((ι X S).obj b.base)⟩ := b.fiber
    let r : P.obj ⟨op ((ι X S).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (P.map ((ι X S).map f.base).op.toLoc).toFunctor.obj q := f.fiber
    let gf : q ⟶ (P.map ((ι X S).map g.base).op.toLoc).toFunctor.obj p := g.fiber
    change ff ≫ (P.map ((ι X S).map f.base).op.toLoc).toFunctor.map gf ≫
        ((P.mapComp ((ι X S).map g.base).op.toLoc ((ι X S).map f.base).op.toLoc).inv ≫
          P.map₂ (eqToHom (congrArg (fun u : (ι X S).obj a.base ⟶ (ι X S).obj c.base => u.op.toLoc)
            ((ι X S).map_comp f.base g.base).symm))).toNatTrans.app p =
      (ff ≫ (P.map ((ι X S).map f.base).op.toLoc).toFunctor.map gf ≫
        (P.mapComp ((ι X S).map g.base).op.toLoc ((ι X S).map f.base).op.toLoc).inv.toNatTrans.app p) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have J_mapHom {e e' : Fibre(S)} (k : e ⟶ e') :
      J_hom ((totalStackMap P (𝟙 S)).map k) ≫ L_P (𝟙 S) e' =
        L_P (𝟙 S) e ≫ J_hom k := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (cartesianLift_comp_ι_map (𝟙 S) k.base).symm ?_
    let p : P.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
    let p' : P.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
    let kf : p ⟶ (P.map ((ι X S).map k.base).op.toLoc).toFunctor.obj p' := k.fiber
    change ((P.map (cartesianLift (F := X) e.base (𝟙 S)).op.toLoc).toFunctor.map kf ≫
        (pbComp (cartesianLift (F := X) e.base (𝟙 S)) ((ι X S).map k.base) p').inv ≫
        pbEq (cartesianLift_comp_ι_map (𝟙 S) k.base) p' ≫
        (pbComp ((ι X S).map ((X.map (𝟙 S).op.toLoc).toFunctor.map k.base))
          (cartesianLift (F := X) e'.base (𝟙 S)) p').hom) ≫
        (P.map ((ι X S).map ((X.map (𝟙 S).op.toLoc).toFunctor.map k.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X S).map ((X.map (𝟙 S).op.toLoc).toFunctor.map k.base))
          (cartesianLift (F := X) e'.base (𝟙 S)) p').inv =
      (𝟙 _ ≫ (P.map (cartesianLift (F := X) e.base (𝟙 S)).op.toLoc).toFunctor.map kf ≫
        (pbComp (cartesianLift (F := X) e.base (𝟙 S)) ((ι X S).map k.base) p').inv) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
    rfl
  have J_idHom {e : Fibre(S)} :
      J_hom (totalStackMapIdHom P S e) = L_P (𝟙 S) e := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_id S e.base).symm ?_
    change pbEq (cart_id S e.base) e.fiber = 𝟙 _ ≫ eqToHom _
    simp only [Category.id_comp]
  have hbase : ((totalStackMap P (𝟙 S)).map k ≫ totalStackMapIdHom P S e').base =
      (totalStackMapIdHom P S e ≫ k).base :=
    (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).hom.naturality k.base
  have hJ : J_hom ((totalStackMap P (𝟙 S)).map k ≫ totalStackMapIdHom P S e') =
      J_hom (totalStackMapIdHom P S e ≫ k) := by
    rw [J_comp, J_comp, J_idHom, J_idHom, J_mapHom]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
  have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr hJ
  exact hfiber

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

/-!
# The action of an isomorphism of composite transformations on labelled arrows
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

section

variable {C : Type u₁} [Category.{v₁} C]

/-- An isomorphism of composites of strong transformations acts naturally on the arrows of the total
categories, by arrows over identities. -/
theorem exists_total_natIso_of_comp_iso {B₁ B₂ B₃ B₄ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a : B₁ ⟶ B₂} {b : B₂ ⟶ B₄} {c : B₁ ⟶ B₃} {d : B₃ ⟶ B₄} (θ : a ≫ b ≅ c ≫ d) :
    ∃ N : CoGrothendieck.map a ⋙ CoGrothendieck.map b ≅
        CoGrothendieck.map c ⋙ CoGrothendieck.map d,
      ∀ x, (N.hom.app x).base = 𝟙 x.base := by
  refine ⟨(CoGrothendieck.mapCompIso a b).symm ≪≫ coGrothendieckMapIso θ ≪≫
    CoGrothendieck.mapCompIso c d, fun x => ?_⟩
  have h : ((coGrothendieckMapIso θ).hom.app x).base = 𝟙 x.base :=
    congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app θ x)
  have h₁ : ((CoGrothendieck.mapCompIso a b).inv.app x).base = 𝟙 x.base := rfl
  have h₂ : ((CoGrothendieck.mapCompIso c d).hom.app x).base = 𝟙 x.base := rfl
  refine (congrArg₂ (fun k l => k ≫ l) h₁ (congrArg₂ (fun k l => k ≫ l) h h₂)).trans ?_
  exact (Category.id_comp _).trans (Category.id_comp _)

end

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

local notation "Lab(" P ")" => Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "Tot(" P ", " α ")" =>
  CoGrothendieck.map ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)

/-- An isomorphism `q ≫ φ ≅ α ≫ q'` of strong transformations of stacks with labels is natural for
arrows with arbitrary labels. Its components have trivial label and lie over identities. -/
theorem exists_labelled_natIso_of_comp_iso
    {B B₁ B₂ B' : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{v, w}}
    {q : B ⟶ B₁} {φ : B₁ ⟶ B'} {α : B ⟶ B₂} {q' : B₂ ⟶ B'} (θ : q ≫ φ ≅ α ≫ q') :
    ∃ N : (Tot(P, q) ⋙ Tot(P, φ)) ⋙ Inc(P, B') ≅ (Tot(P, α) ⋙ Tot(P, q')) ⋙ Inc(P, B'),
      (∀ x, ∃ n : (Tot(P, φ)).obj ((Tot(P, q)).obj x) ⟶ (Tot(P, q')).obj ((Tot(P, α)).obj x),
        n.base = 𝟙 x.base ∧ Inc(P, B').map n = N.hom.app x) ∧
      ∀ {x y : ((P).singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
        (ψ : Inc(P, B).obj x ⟶ Inc(P, B).obj y),
        labelledArrowMap φ (x := (Tot(P, q)).obj x) (y := (Tot(P, q)).obj y)
            (labelledArrowMap q ψ) ≫ N.hom.app y =
          N.hom.app x ≫ labelledArrowMap q' (x := (Tot(P, α)).obj x) (y := (Tot(P, α)).obj y)
            (labelledArrowMap α ψ) := by
  let U := (unopUnop Lab(P)).toPseudofunctor
  let Θ : U.whiskerLeft q ≫ U.whiskerLeft φ ≅ U.whiskerLeft α ≫ U.whiskerLeft q' :=
    StrongTrans.isoMk
      (fun u => Iso.mk (θ.hom.as.app (U.obj u)) (θ.inv.as.app (U.obj u))
        (congrArg (fun m => m.as.app (U.obj u)) θ.hom_inv_id)
        (congrArg (fun m => m.as.app (U.obj u)) θ.inv_hom_id))
      (fun u => θ.hom.as.naturality (U.map u))
  obtain ⟨N, hN⟩ := exists_total_natIso_of_comp_iso Θ
  let I := Inc(P, B)
  let N' : (Tot(P, q) ⋙ Tot(P, φ)) ⋙ Inc(P, B') ≅ (Tot(P, α) ⋙ Tot(P, q')) ⋙ Inc(P, B') :=
    NatIso.ofComponents (fun x => N.app (I.obj x)) (fun {x y} f => N.hom.naturality (I.map f))
  refine ⟨N', fun x => ?_, fun {x y} ψ => N.hom.naturality ψ⟩
  have hb : (N.hom.app (I.obj x)).base = 𝟙 (I.obj x).base := hN (I.obj x)
  obtain ⟨n, hn, hn'⟩ := exists_labelledTotalInclusion_map_eq_of_label
    (x := (Tot(P, φ)).obj ((Tot(P, q)).obj x)) (y := (Tot(P, q')).obj ((Tot(P, α)).obj x))
    (N.hom.app (I.obj x))
    ((congrArg (fun k : (I.obj x).base ⟶ (I.obj x).base => P.singleObjFiber k.unop) hb).trans
      (P.singleObjFiber_id _))
  exact ⟨n, hn.trans (congrArg
    (fun k : (I.obj x).base ⟶ (I.obj x).base => k.unop.base.unop) hb), hn'⟩

end HodgeAtoms.Stack

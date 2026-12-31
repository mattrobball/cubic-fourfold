module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "ModIso[" Src ", " Tgt "]" =>
  @Iso (Pseudofunctor.StrongTrans Src Tgt)
    (Pseudofunctor.StrongTrans.homCategory (F := Src) (G := Tgt))

variable {X Y Z : StackInGroupoids.{u}}

set_option maxHeartbeats 1500000 in
/-- Paste two section pairs using the composition comparison of the space pseudofunctors. -/
def etaleCompositeSectionPair
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (U : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    (sectionPairPresheaf (g.vcomp f) V hX hZ).obj (op W) := by
  refine ⟨t.1 ≫ s.1, ?_⟩
  let p := SpaceMap t.1.hom
  let q := SpaceMap s.1.hom
  let A := (ofAlgSpace W.V).toSchPseudofunctor
  let B := (ofAlgSpace U.V).toSchPseudofunctor
  let C := (ofAlgSpace V.V).toSchPseudofunctor
  let F := X.toSchPseudofunctor
  let G := Y.toSchPseudofunctor
  have hs : ModIso[B, F] (q.vcomp V.v) (U.v.vcomp f) := s.2
  have ht : ModIso[A, G] (p.vcomp U.v) (W.v.vcomp g) := t.2
  let hcomp : ModIso[A, C] (SpaceMap (t.1.hom ≫ s.1.hom)) (p.vcomp q) :=
    CategoryTheory.Pseudofunctor.ofPresheafMapComp t.1.hom s.1.hom
  let e₁ : ModIso[A, F] ((SpaceMap (t.1.hom ≫ s.1.hom)).vcomp V.v) ((p.vcomp q).vcomp V.v) :=
    Bicategory.whiskerRightIso hcomp V.v
  let e₂ : ModIso[A, F] ((p.vcomp q).vcomp V.v) (p.vcomp (q.vcomp V.v)) :=
    Pseudofunctor.StrongTrans.associator p q V.v
  let e₃ : ModIso[A, F] (p.vcomp (q.vcomp V.v)) (p.vcomp (U.v.vcomp f)) :=
    Bicategory.whiskerLeftIso p hs
  let e₄ : ModIso[A, F] (p.vcomp (U.v.vcomp f)) ((p.vcomp U.v).vcomp f) :=
    (Pseudofunctor.StrongTrans.associator p U.v f).symm
  let e₅ : ModIso[A, F] ((p.vcomp U.v).vcomp f) ((W.v.vcomp g).vcomp f) :=
    Bicategory.whiskerRightIso (a := A) (b := G) (c := F) ht f
  let e₆ : ModIso[A, F] ((W.v.vcomp g).vcomp f) (W.v.vcomp (g.vcomp f)) :=
    Pseudofunctor.StrongTrans.associator W.v g f
  exact e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅ ≪≫ e₆


end HodgeAtoms.Stack

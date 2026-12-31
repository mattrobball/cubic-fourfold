module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "ModIso[" Src ", " Tgt "]" =>
  @Iso (Pseudofunctor.StrongTrans Src Tgt)
    (Pseudofunctor.StrongTrans.homCategory (F := Src) (G := Tgt))

/-- The comparison of a pasted section pair is the composite of the composition comparison of
space maps, the two given comparisons and associators. -/
theorem etaleCompositeSectionPair_snd {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (U : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    let p := SpaceMap t.1.hom
    let q := SpaceMap s.1.hom
    let A := (ofAlgSpace W.V).toSchPseudofunctor
    let B := (ofAlgSpace U.V).toSchPseudofunctor
    let C := (ofAlgSpace V.V).toSchPseudofunctor
    let F := X.toSchPseudofunctor
    let G := Y.toSchPseudofunctor
    letI : Category (Pseudofunctor.StrongTrans A F) :=
      Pseudofunctor.StrongTrans.homCategory (F := A) (G := F)
    let hs : ModIso[B, F] (q.vcomp V.v) (U.v.vcomp f) := s.2
    let ht : ModIso[A, G] (p.vcomp U.v) (W.v.vcomp g) := t.2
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
    (etaleCompositeSectionPair f g hX hY hZ V U W s t).2 =
      e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅ ≪≫ e₆ := by
  intro p q A B C F G hs ht hcomp e₁ e₂ e₃ e₄ e₅ e₆
  rfl

end HodgeAtoms.Stack

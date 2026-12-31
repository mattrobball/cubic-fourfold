module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w u' v'

/-- A 2-isomorphism `r ≫ TV ≅ TU ≫ s` in `Cat`, read through identifications `TU = PU` and
`TV = PV` of 1-morphisms with functors, as an isomorphism of functors. -/
noncomputable def catDeconj {XU XV YU YV : Cat.{v', u'}} (r : XU ⟶ XV) (s : YU ⟶ YV)
    {TU : XU ⟶ YU} {TV : XV ⟶ YV} {PU : XU ⥤ YU} {PV : XV ⥤ YV}
    (hU : TU = PU.toCatHom) (hV : TV = PV.toCatHom) (N : r ≫ TV ≅ TU ≫ s) :
    r.toFunctor ⋙ PV ≅ PU ⋙ s.toFunctor :=
  Cat.Hom.toNatIso ((eqToIso (congrArg (fun F => r ≫ F) hV)).symm ≪≫ N ≪≫
    eqToIso (congrArg (fun F => F ≫ s) hU))

/-- The 2-isomorphism is recovered from `catDeconj` by conjugating back. -/
theorem catDeconj_spec {XU XV YU YV : Cat.{v', u'}} (r : XU ⟶ XV) (s : YU ⟶ YV)
    {TU : XU ⟶ YU} {TV : XV ⟶ YV} {PU : XU ⥤ YU} {PV : XV ⥤ YV}
    (hU : TU = PU.toCatHom) (hV : TV = PV.toCatHom) (N : r ≫ TV ≅ TU ≫ s) :
    N = eqToIso (congrArg (fun F => r ≫ F) hV) ≪≫ Cat.Hom.isoMk (catDeconj r s hU hV N) ≪≫
      eqToIso (congrArg (fun F => F ≫ s) hU.symm) := by
  subst hU hV
  ext
  simp [catDeconj]

open scoped Pseudofunctor.StrongTrans in
/-- A conjugated form of the naturality isomorphism of a strong transformation carries over
along an equality of strong transformations. -/
theorem naturality_conj_of_eq {B : Type*} [Category B]
    {X Y : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}} {τ τ' : X ⟶ Y} (h : τ = τ')
    {a b : LocallyDiscrete B} (f : a ⟶ b) {Pa : X.obj a ⥤ Y.obj a} {Pb : X.obj b ⥤ Y.obj b}
    (hPa : τ.app a = Pa.toCatHom) (hPb : τ.app b = Pb.toCatHom)
    (hPa' : τ'.app a = Pa.toCatHom) (hPb' : τ'.app b = Pb.toCatHom)
    (α : (X.map f).toFunctor ⋙ Pb ≅ Pa ⋙ (Y.map f).toFunctor)
    (hα : τ'.naturality f = eqToIso (congrArg (fun F => X.map f ≫ F) hPb') ≪≫
      Cat.Hom.isoMk α ≪≫ eqToIso (congrArg (fun F => F ≫ Y.map f) hPa'.symm)) :
    τ.naturality f = eqToIso (congrArg (fun F => X.map f ≫ F) hPb) ≪≫
      Cat.Hom.isoMk α ≪≫ eqToIso (congrArg (fun F => F ≫ Y.map f) hPa.symm) := by
  subst h
  exact hα

open scoped Pseudofunctor.StrongTrans in
/-- The naturality square of a modification between two composites of strong transformations
into `Cat`, whose components are identified with functors, reduces to the pointwise pasted
square of the functor comparisons. -/
theorem pasted_modification_square_two {B : Type*} [Category B]
    {X Y Y' Z : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
    (T : X ⟶ Y) (S : Y ⟶ Z) (T' : X ⟶ Y') (S' : Y' ⟶ Z)
    {a b : LocallyDiscrete B} (f : a ⟶ b)
    {Pa : X.obj a ⥤ Y.obj a} {Pb : X.obj b ⥤ Y.obj b}
    {Qa : Y.obj a ⥤ Z.obj a} {Qb : Y.obj b ⥤ Z.obj b}
    {Pa' : X.obj a ⥤ Y'.obj a} {Pb' : X.obj b ⥤ Y'.obj b}
    {Qa' : Y'.obj a ⥤ Z.obj a} {Qb' : Y'.obj b ⥤ Z.obj b}
    (hPa : T.app a = Pa.toCatHom) (hPb : T.app b = Pb.toCatHom)
    (hQa : S.app a = Qa.toCatHom) (hQb : S.app b = Qb.toCatHom)
    (hPa' : T'.app a = Pa'.toCatHom) (hPb' : T'.app b = Pb'.toCatHom)
    (hQa' : S'.app a = Qa'.toCatHom) (hQb' : S'.app b = Qb'.toCatHom)
    (α : (X.map f).toFunctor ⋙ Pb ≅ Pa ⋙ (Y.map f).toFunctor)
    (β : (Y.map f).toFunctor ⋙ Qb ≅ Qa ⋙ (Z.map f).toFunctor)
    (α' : (X.map f).toFunctor ⋙ Pb' ≅ Pa' ⋙ (Y'.map f).toFunctor)
    (β' : (Y'.map f).toFunctor ⋙ Qb' ≅ Qa' ⋙ (Z.map f).toFunctor)
    (hα : T.naturality f = eqToIso (congrArg (fun F => X.map f ≫ F) hPb) ≪≫
      Cat.Hom.isoMk α ≪≫ eqToIso (congrArg (fun F => F ≫ Y.map f) hPa.symm))
    (hβ : S.naturality f = eqToIso (congrArg (fun F => Y.map f ≫ F) hQb) ≪≫
      Cat.Hom.isoMk β ≪≫ eqToIso (congrArg (fun F => F ≫ Z.map f) hQa.symm))
    (hα' : T'.naturality f = eqToIso (congrArg (fun F => X.map f ≫ F) hPb') ≪≫
      Cat.Hom.isoMk α' ≪≫ eqToIso (congrArg (fun F => F ≫ Y'.map f) hPa'.symm))
    (hβ' : S'.naturality f = eqToIso (congrArg (fun F => Y'.map f ≫ F) hQb') ≪≫
      Cat.Hom.isoMk β' ≪≫ eqToIso (congrArg (fun F => F ≫ Z.map f) hQa'.symm))
    (θa : Pa' ⋙ Qa' ≅ Pa ⋙ Qa) (θb : Pb' ⋙ Qb' ≅ Pb ⋙ Qb)
    (hsq : ∀ x : X.obj a, θb.hom.app ((X.map f).toFunctor.obj x) ≫
        Qb.map (α.hom.app x) ≫ β.hom.app (Pa.obj x) =
      Qb'.map (α'.hom.app x) ≫ β'.hom.app (Pa'.obj x) ≫
        (Z.map f).toFunctor.map (θa.hom.app x)) :
    Bicategory.whiskerLeft (X.map f)
        (eqToHom (congrArg₂ (· ≫ ·) hPb hQb) ≫ (Cat.Hom.isoMk θb.symm).hom ≫
          eqToHom (congrArg₂ (· ≫ ·) hPb' hQb').symm) ≫
      ((T' ≫ S').naturality f).hom =
    ((T ≫ S).naturality f).hom ≫ Bicategory.whiskerRight
      (eqToHom (congrArg₂ (· ≫ ·) hPa hQa) ≫ (Cat.Hom.isoMk θa.symm).hom ≫
        eqToHom (congrArg₂ (· ≫ ·) hPa' hQa').symm) (Z.map f) := by
  rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, hα, hβ, hα', hβ']
  erw [vcomp_naturality_conj (X.map f).toFunctor (Y.map f).toFunctor (Z.map f).toFunctor
      hPa hPb hQa hQb α β,
    vcomp_naturality_conj (X.map f).toFunctor (Y'.map f).toFunctor (Z.map f).toFunctor
      hPa' hPb' hQa' hQb' α' β']
  refine naturality_eqToHom_conj (X.map f).toFunctor (Z.map f).toFunctor
    (congrArg₂ (· ≫ ·) hPa hQa) (congrArg₂ (· ≫ ·) hPa' hQa')
    (congrArg₂ (· ≫ ·) hPb hQb) (congrArg₂ (· ≫ ·) hPb' hQb') _ _ θa.inv θb.inv ?_
  ext x
  have h := hsq x
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id,
    Category.assoc]
  rw [← cancel_epi (θb.hom.app ((X.map f).toFunctor.obj x)), Iso.hom_inv_id_app_assoc]
  erw [Category.id_comp, Category.id_comp]
  rw [reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- `catDeconj` at an object: the given 2-isomorphism at that object, between the object
identifications. -/
theorem catDeconj_hom_app {XU XV YU YV : Cat.{v', u'}} (r : XU ⟶ XV) (s : YU ⟶ YV)
    {TU : XU ⟶ YU} {TV : XV ⟶ YV} {PU : XU ⥤ YU} {PV : XV ⥤ YV}
    (hU : TU = PU.toCatHom) (hV : TV = PV.toCatHom) (N : r ≫ TV ≅ TU ≫ s) (x : XU) :
    (catDeconj r s hU hV N).hom.app x =
      eqToHom (congrArg (fun F => F.toFunctor.obj (r.toFunctor.obj x)) hV.symm) ≫
        N.hom.toNatTrans.app x ≫
        eqToHom (congrArg (fun F => s.toFunctor.obj (F.toFunctor.obj x)) hU) := by
  subst hU hV
  simp [catDeconj]

/-- An `eqToHom` between quotient objects acts on sections by the cast along the equality. -/
theorem quotient_eqToHom_apply {C' : Type u} [Category.{v} C']
    {J' : GrothendieckTopology C'} {A' B' : Sheaf J' AddCommGrpCat.{w}} {d' : A' ⟶ B'}
    {x y : QuotientObject J' A' B' d'} (h : x = y) (W : C'ᵒᵖ) (s : x.torsor.sheaf.obj.obj W) :
    (eqToHom h).toIso.hom.hom.hom.app W s =
      cast (congrArg (fun z : QuotientObject J' A' B' d' => z.torsor.sheaf.obj.obj W) h) s := by
  cases h
  rfl

end HodgeAtoms.Stack

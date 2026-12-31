module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_chain
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor

/-!
# Fibres of a scalar chain over a slice

On fibres, a morphism from a restricted scalar presentation compared with a pushforward is the
slice transport of quotient torsors followed by the pushforward.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

set_option quotPrecheck false in
local notation "pur[" O "]" => (multiplicativeScalarRestrictionSection (O).obj).toFunctor
set_option quotPrecheck false in
local notation "PresentedBy[" J ", " O ", " H ", " h ", " d "]" =>
  ((H).reindex (multiplicativeScalarRestrictionSection (O).obj).toFunctor).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection (O).obj).toFunctor h)
    (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))
set_option quotPrecheck false in
local notation "ScalarIsos[" O ", " H ", " η ", " d "]" =>
  ∀ (U : _) (s : (O).obj.obj (op U)),
    ((H).diagram.map ((Grothendieck.ι (scalarMonoids (O).obj) (op U)).map
      (show (SingleObj.star ((O).obj.obj (op U))) ⟶ SingleObj.star ((O).obj.obj (op U)) from
        s)).toLoc).toFunctor ⋙ ((η).toStrongTrans.app ⟨op U⟩).toFunctor ≅
      ((η).toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar (d).hom U s
set_option quotPrecheck false in
local notation "Pushforward[" J ", " O ", " d ", " e "]" =>
  (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e))
    (quotientPicardRestriction J _) (quotientPicardRestriction J _)


variable {U : C} [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
local notation "SliceTransport[" J ", " O ", " U ", " d "]" =>
  ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).reindex
      (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (GrothendieckTopology.over J U)
      ((SheafOfModules.toSheaf (Sheaf.over O U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (GrothendieckTopology.over J U) _)

/-- On fibres, the slice transport followed by an additive pushforward is the transport of quotient
torsors followed by the pushforward. -/
theorem SliceTransportData.app_comp_app {d : Arrow (SheafOfModules.{w} O)}
    {Y : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {ms : ∀ (V : Over U) (_ : O.obj.obj (op V.left)),
      sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V}
    {msgen : ∀ (V : Over U) (s : O.obj.obj (op V.left))
      (x : sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V) (W : Over V)
      (_ : x.torsor.sheaf.obj.obj (op W)), ((ms V s).obj x).torsor.sheaf.obj.obj (op W)}
    {ηcan : ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).reindex
        (Over.forget U).op).Hom (PicardStackDiagram.ofArrow (J.over U) Y)
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
      (quotientPicardRestriction (J.over U) _)}
    (D : SliceTransportData (d := d) ms msgen ηcan)
    {Z : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {f : Y ⟶ Z}
    {q : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj d) ⟶ Z} (hq : HEq f q)
    {g : (PicardStackDiagram.ofArrow (J.over U) Y).Hom (PicardStackDiagram.ofArrow (J.over U) Z)
      (quotientPicardRestriction (J.over U) Y) (quotientPicardRestriction (J.over U) Z)}
    (hg : IsAdditiveQuotientPushforward (J.over U) f g) (V : Over U) :
    (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ⋙ (g.toStrongTrans.app ⟨op V⟩).toFunctor =
      fwdFunctor J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
          ((SheafOfModules.toSheaf O).mapArrow.obj d).right
          ((SheafOfModules.toSheaf O).mapArrow.obj d).hom U V ⋙
        QuotientObject.pushforward (J := (J.over U).over V)
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map q).left
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map q).right
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map q).w.symm := by
  refine Eq.trans ?_ (D.app_comp_pushforward hq V)
  exact congrArg ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ⋙ ·) (hg.app_eq V)

/-- Reassociation of a composite of an identity functor and three functors. -/
theorem id_comp_comp_comp_assoc {A B D E : Type*} [Category* A] [Category* B] [Category* D]
    [Category* E] (F : A ⥤ B) (G : B ⥤ D) (K : D ⥤ E) :
    (𝟭 A ⋙ F ⋙ G) ⋙ K = F ⋙ (G ⋙ K) :=
  rfl

/-- The fibre of a morphism from a restricted scalar presentation compared with a pushforward. -/
@[blueprint "slice_scalar_chain_fibre"]
theorem IsScalarChain.nonempty_slice_fibre_iso {d : Arrow (SheafOfModules.{w} O)}
    {dU : Arrow (SheafOfModules.{w} (O.over U))}
    {t : (SheafOfModules.overFunctor O U).mapArrow.obj d ⟶ dU}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {η : PresentedBy[J, O, H, h, d]} {σ : ScalarIsos[O, H, η, d]}
    {hσ : ScalarPresentationLaws d H h η σ}
    {ηcan : SliceTransport[J, O, U, d]} {D : SlicePresentationData U η ηcan σ}
    {HU : PicardStackDiagram (Grothendieck (scalarMonoids (O.over U).obj))} {hU : HU.Transition}
    {ηU : PresentedBy[(J.over U), (O.over U), HU, hU, dU]} {σU : ScalarIsos[(O.over U), HU, ηU, dU]}
    {hσU : ScalarPresentationLaws dU HU hU ηU σU}
    {gt : Pushforward[(J.over U), (O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d), dU]}
    {hgt : IsAdditiveQuotientPushforward (J.over U)
      ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t) gt}
    {a : (H.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom HU
      (PicardStackDiagram.reindexTransition _ h) hU}
    {moda : Pseudofunctor.StrongTrans.Modification ((a.reindex pur[O.over U]).comp ηU).toStrongTrans
      ((slicePresentation U η ηcan).comp gt).toStrongTrans}
    (ha : IsScalarChain hgt (D.laws hσ) hσU a moda)
    {sq : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj ((SheafOfModules.toSheaf O).mapArrow.obj d)
      ⟶ (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU}
    (hsq : HEq ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t) sq) (V : Over U) :
    Nonempty ((a.toStrongTrans.app ⟨(pur[O.over U]).obj (op V)⟩).toFunctor ⋙
        (ηU.toStrongTrans.app ⟨op V⟩).toFunctor ≅
      (η.toStrongTrans.app ⟨op V.left⟩).toFunctor ⋙
        fwdFunctor J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
          ((SheafOfModules.toSheaf O).mapArrow.obj d).right
          ((SheafOfModules.toSheaf O).mapArrow.obj d).hom U V ⋙
        QuotientObject.pushforward (J := (J.over U).over V)
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map sq).left
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map sq).right
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map sq).w.symm) := by
  have i := presentationSquareIso (O := O.over U) (κ := ηU) (η := slicePresentation U η ηcan)
    (g := gt) (θ := a.reindex pur[O.over U]) moda ha.isIso (op V)
  have h₀ : ((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor ⋙
      (gt.toStrongTrans.app ⟨op V⟩).toFunctor =
        (η.toStrongTrans.app ⟨op V.left⟩).toFunctor ⋙
          ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ⋙ (gt.toStrongTrans.app ⟨op V⟩).toFunctor) :=
    id_comp_comp_comp_assoc (η.toStrongTrans.app ⟨op V.left⟩).toFunctor
      (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor (gt.toStrongTrans.app ⟨op V⟩).toFunctor
  have h₁ := congrArg ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor ⋙ ·)
    (D.transport.app_comp_app hsq hgt V)
  exact ⟨i ≪≫ eqToIso (h₀.trans h₁)⟩

end HodgeAtoms.Stack

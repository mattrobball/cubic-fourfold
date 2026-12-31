module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_chain
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.reindex_coherences.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_linear_arrow

/-!
# Scalar chains from a restricted presentation to a presentation over a slice

A map of arrows of abelian sheaves over a slice, linear for the scalars of the slice, lifts to a
morphism from the restriction of a presented scalar diagram to one presented over the slice. The
morphism is compared with a pushforward, is an equivalence when the map is an isomorphism, is natural
for squares, and has the expected fibres.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite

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

/-- An additive pushforward along a map which agrees with an isomorphism, up to an equality of
sources, is an equivalence. -/
theorem isEquivalence_of_isAdditiveQuotientPushforward {S : Type*} [Category* S]
    {J : GrothendieckTopology S} [∀ U : S, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : S, (J.over U).WEqualsLocallyBijective (Type w)]
    {Y Y' Z : Arrow (Sheaf J AddCommGrpCat.{w})} (p : Y = Y') (e : Y' ≅ Z) {f : Y ⟶ Z}
    (hf : HEq f e.hom)
    {g : (PicardStackDiagram.ofArrow J Y).Hom (PicardStackDiagram.ofArrow J Z)
      (quotientPicardRestriction J Y) (quotientPicardRestriction J Z)}
    (hg : IsAdditiveQuotientPushforward J f g) : PicardStackDiagram.IsEquivalence g := by
  subst p
  obtain rfl := eq_of_heq hf
  rw [additiveQuotientPushforward_unique J hg (additiveQuotientPushforward_spec J e.hom)]
  exact additiveQuotientPushforward_iso_isEquivalence J e

/-- A square of maps of arrows commutes when a square agreeing with its image under a faithful
functor does. -/
theorem arrow_square_of_faithful {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) [F.Faithful]
    {x y z z' : Arrow A} {m : x ⟶ y} {mU : z ⟶ z'} {t : x ⟶ z} {t' : y ⟶ z'} {x' y' : Arrow B}
    (px : F.mapArrow.obj x = x') (py : F.mapArrow.obj y = y') {m' : x' ⟶ y'}
    (hm : HEq (F.mapArrow.map m) m') {τ : x' ⟶ F.mapArrow.obj z} {τ' : y' ⟶ F.mapArrow.obj z'}
    (ht : HEq (F.mapArrow.map t) τ) (ht' : HEq (F.mapArrow.map t') τ')
    (nat : m' ≫ τ' = τ ≫ F.mapArrow.map mU) : m ≫ t' = t ≫ mU := by
  subst px py
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq ht'
  have hs : F.mapArrow.map (m ≫ t') = F.mapArrow.map (t ≫ mU) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, nat]
  exact Arrow.hom_ext _ _ (F.map_injective (congrArg (fun q => q.left) hs))
    (F.map_injective (congrArg (fun q => q.right) hs))

/-- Restricting a map of arrows of modules to a slice and forgetting the scalars is the restriction
of the underlying map. -/
theorem overFunctor_mapArrow_map_heq {d e : Arrow (SheafOfModules.{w} O)} (m : d ⟶ e) :
    HEq ((SheafOfModules.toSheaf (O.over U)).mapArrow.map
        ((SheafOfModules.overFunctor O U).mapArrow.map m))
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map
        ((SheafOfModules.toSheaf O).mapArrow.map m)) :=
  HEq.rfl

/-- A square of maps of arrows of modules over a slice commutes when its square of underlying maps
of arrows of abelian sheaves does. -/
theorem overFunctor_arrow_square {d e : Arrow (SheafOfModules.{w} O)} (m : d ⟶ e)
    {dU eU : Arrow (SheafOfModules.{w} (O.over U))} (mU : dU ⟶ eU)
    (t : (SheafOfModules.overFunctor O U).mapArrow.obj d ⟶ dU)
    (t' : (SheafOfModules.overFunctor O U).mapArrow.obj e ⟶ eU)
    {τ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj d) ⟶
        (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU}
    {τ' : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj e) ⟶
        (SheafOfModules.toSheaf (O.over U)).mapArrow.obj eU}
    (ht : HEq ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t) τ)
    (ht' : HEq ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t') τ')
    (nat : (J.overPullback AddCommGrpCat.{w} U).mapArrow.map
        ((SheafOfModules.toSheaf O).mapArrow.map m) ≫ τ' =
      τ ≫ (SheafOfModules.toSheaf (O.over U)).mapArrow.map mU) :
    (SheafOfModules.overFunctor O U).mapArrow.map m ≫ t' = t ≫ mU :=
  arrow_square_of_faithful (SheafOfModules.toSheaf (O.over U))
    (x' := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj d))
    (y' := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj e))
    rfl rfl
    (m' := (J.overPullback AddCommGrpCat.{w} U).mapArrow.map
      ((SheafOfModules.toSheaf O).mapArrow.map m))
    (overFunctor_mapArrow_map_heq m) (τ := τ) (τ' := τ') ht ht' nat

/-- A morphism from the restriction of a presented scalar diagram to one presented over the slice,
compared with the pushforward along a map of arrows of modules with a given underlying map. -/
@[blueprint "slice_scalar_chain_data"]
structure SliceChainData {d : Arrow (SheafOfModules.{w} O)}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {η : PresentedBy[J, O, H, h, d]} {σ : ScalarIsos[O, H, η, d]}
    (hσ : ScalarPresentationLaws d H h η σ)
    {dU : Arrow (SheafOfModules.{w} (O.over U))}
    {HU : PicardStackDiagram (Grothendieck (scalarMonoids (O.over U).obj))} {hU : HU.Transition}
    {ηU : PresentedBy[(J.over U), (O.over U), HU, hU, dU]} {σU : ScalarIsos[(O.over U), HU, ηU, dU]}
    (hσU : ScalarPresentationLaws dU HU hU ηU σU)
    (τ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj d) ⟶
        (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU) where
  /-- The map of arrows of modules. -/
  map : (SheafOfModules.overFunctor O U).mapArrow.obj d ⟶ dU
  map_heq : HEq ((SheafOfModules.toSheaf (O.over U)).mapArrow.map map) τ
  /-- The slice transport of the quotient diagram. -/
  transport : SliceTransport[J, O, U, d]
  /-- The scalar comparisons of the restricted presentation. -/
  data : SlicePresentationData U η transport σ
  /-- The pushforward. -/
  push : Pushforward[(J.over U), (O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d), dU]
  push_spec : IsAdditiveQuotientPushforward (J.over U)
    ((SheafOfModules.toSheaf (O.over U)).mapArrow.map map) push
  /-- The morphism of scalar diagrams. -/
  chain : (H.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom HU
    (PicardStackDiagram.reindexTransition _ h) hU
  /-- The comparison with the pushforward. -/
  comparison : Pseudofunctor.StrongTrans.Modification
    ((chain.reindex pur[O.over U]).comp ηU).toStrongTrans
    ((slicePresentation U η transport).comp push).toStrongTrans
  isScalarChain : IsScalarChain push_spec (data.laws hσ) hσU chain comparison

/-- A linear map of arrows lifts to a morphism of scalar diagrams over the slice. -/
@[blueprint "slice_scalar_chain_data_exists"]
theorem nonempty_sliceChainData {d : Arrow (SheafOfModules.{w} O)}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {η : PresentedBy[J, O, H, h, d]} {σ : ScalarIsos[O, H, η, d]}
    (hσ : ScalarPresentationLaws d H h η σ)
    {dU : Arrow (SheafOfModules.{w} (O.over U))}
    {HU : PicardStackDiagram (Grothendieck (scalarMonoids (O.over U).obj))} {hU : HU.Transition}
    {ηU : PresentedBy[(J.over U), (O.over U), HU, hU, dU]} {σU : ScalarIsos[(O.over U), HU, ηU, dU]}
    (hσU : ScalarPresentationLaws dU HU hU ηU σU)
    (τ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj d) ⟶
        (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU)
    (hlin₀ : ∀ (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj d.left).val.obj V),
      τ.left.hom.app V (s • m) = s • (show dU.left.val.obj V from τ.left.hom.app V m))
    (hlin₁ : ∀ (V : (Over U)ᵒᵖ) (s : (O.over U).obj.obj V)
      (m : ((SheafOfModules.overFunctor O U).obj d.right).val.obj V),
      τ.right.hom.app V (s • m) = s • (show dU.right.val.obj V from τ.right.hom.app V m))
    (hη : H.MonoidalCoherences h) (hηU : PicardStackDiagram.IsEquivalence ηU)
    (hHU : HU.MonoidalCoherences hU) : Nonempty (SliceChainData hσ hσU τ) := by
  obtain ⟨t, ht⟩ := exists_overFunctor_arrow_hom (d := d) (e := dU) τ hlin₀ hlin₁
  obtain ⟨ηcan, ⟨S₀⟩⟩ := exists_moduleSliceTransport U d
  obtain ⟨S⟩ := nonempty_slicePresentationData U η _ σ S₀
  have hgt := additiveQuotientPushforward_spec (J.over U)
    ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t)
  obtain ⟨a, mod, ha⟩ := exists_scalarChain_of_pushforward hgt hηU
    (hη.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)) hHU (S.laws hσ) hσU
  exact ⟨⟨t, heq_of_eq ht, ηcan, S, _, hgt, a, mod, ha⟩⟩

namespace SliceChainData

variable {d : Arrow (SheafOfModules.{w} O)}
  {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
  {η : PresentedBy[J, O, H, h, d]} {σ : ScalarIsos[O, H, η, d]}
  {hσ : ScalarPresentationLaws d H h η σ}
  {dU : Arrow (SheafOfModules.{w} (O.over U))}
  {HU : PicardStackDiagram (Grothendieck (scalarMonoids (O.over U).obj))} {hU : HU.Transition}
  {ηU : PresentedBy[(J.over U), (O.over U), HU, hU, dU]} {σU : ScalarIsos[(O.over U), HU, ηU, dU]}
  {hσU : ScalarPresentationLaws dU HU hU ηU σU}
  {τ : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
    ((SheafOfModules.toSheaf O).mapArrow.obj d) ⟶
      (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU}
  (D : SliceChainData hσ hσU τ)

include D

/-- The morphism over an isomorphism of arrows is an equivalence. -/
theorem isEquivalence (hη : PicardStackDiagram.IsEquivalence η)
    (hηU : PicardStackDiagram.IsEquivalence ηU)
    (e : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj d) ≅
        (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU) (he : τ = e.hom) :
    PicardStackDiagram.IsEquivalence D.chain := by
  subst he
  exact D.isScalarChain.isEquivalence
    (slicePresentation_isEquivalence _ hη _ D.data.transport.app_isEquivalence) hηU
    (isEquivalence_of_isAdditiveQuotientPushforward (J := J.over U)
      (Y := (SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d))
      (Y' := (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
        ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (Z := (SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU) rfl e D.map_heq D.push_spec)

/-- The fibres of the morphism. -/
theorem nonempty_fibre_iso (V : Over U) :
    Nonempty ((D.chain.toStrongTrans.app ⟨(pur[O.over U]).obj (op V)⟩).toFunctor ⋙
        (ηU.toStrongTrans.app ⟨op V⟩).toFunctor ≅
      (η.toStrongTrans.app ⟨op V.left⟩).toFunctor ⋙
        fwdFunctor J ((SheafOfModules.toSheaf O).mapArrow.obj d).left
          ((SheafOfModules.toSheaf O).mapArrow.obj d).right
          ((SheafOfModules.toSheaf O).mapArrow.obj d).hom U V ⋙
        QuotientObject.pushforward (J := (J.over U).over V)
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map τ).left
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map τ).right
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map τ).w.symm) :=
  D.isScalarChain.nonempty_slice_fibre_iso (hσ := hσ) D.map_heq V

/-- The restriction of the morphism to scalar one. -/
theorem exists_pushforward :
    ∃ gt : (PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
            ((SheafOfModules.toSheaf O).mapArrow.obj d))).Hom
        (PicardStackDiagram.ofArrow (J.over U) ((SheafOfModules.toSheaf (O.over U)).mapArrow.obj dU))
        (quotientPicardRestriction (J.over U) _) (quotientPicardRestriction (J.over U) _),
      IsAdditiveQuotientPushforward (J.over U) τ gt ∧
      PicardStackMorphism.IsIsomorphic
        ((D.chain.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).comp ηU)
        (((slicePureComparison O U H h).comp ((η.reindex (Over.forget U).op).comp
          (quotientPicardSliceRestriction J U ((SheafOfModules.toSheaf O).mapArrow.obj d)))).comp gt) := by
  obtain ⟨gt, h₁, h₂⟩ := D.data.transport.exists_pushforward_isIsomorphic D.map_heq D.push_spec
  exact ⟨gt, h₁, h₂ (slicePureComparison O U H h) (η.reindex (Over.forget U).op)
    (c := (D.chain.reindex (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).comp
      ηU) ⟨D.comparison, D.isScalarChain.isIso, D.isScalarChain.monoidal⟩⟩

omit D in
/-- The morphisms over the two sides of a square are natural for scalar chains over its other sides. -/
theorem square {e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
    {K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {k : K.Transition}
    {κ : PresentedBy[J, O, K, k, e]} {σ' : ScalarIsos[O, K, κ, e]}
    {hσ' : ScalarPresentationLaws e K k κ σ'}
    {eU : Arrow (SheafOfModules.{w} (O.over U))} {mU : dU ⟶ eU}
    {KU : PicardStackDiagram (Grothendieck (scalarMonoids (O.over U).obj))} {kU : KU.Transition}
    {κU : PresentedBy[(J.over U), (O.over U), KU, kU, eU]} {σU' : ScalarIsos[(O.over U), KU, κU, eU]}
    {hσU' : ScalarPresentationLaws eU KU kU κU σU'}
    {τ' : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
      ((SheafOfModules.toSheaf O).mapArrow.obj e) ⟶
        (SheafOfModules.toSheaf (O.over U)).mapArrow.obj eU}
    (D : SliceChainData hσ hσU τ) (D' : SliceChainData hσ' hσU' τ')
    (nat : (J.overPullback AddCommGrpCat.{w} U).mapArrow.map
        ((SheafOfModules.toSheaf O).mapArrow.map m) ≫ τ' =
      τ ≫ (SheafOfModules.toSheaf (O.over U)).mapArrow.map mU)
    {g : Pushforward[J, O, d, e]}
    {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
    {cc : H.Hom K h k}
    {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp κ).toStrongTrans
      (η.comp g).toStrongTrans}
    (hc : IsScalarChain hg hσ hσ' cc mod)
    {gU : Pushforward[(J.over U), (O.over U), dU, eU]}
    {hgU : IsAdditiveQuotientPushforward (J.over U)
      ((SheafOfModules.toSheaf (O.over U)).mapArrow.map mU) gU}
    {ccU : HU.Hom KU hU kU}
    {modU : Pseudofunctor.StrongTrans.Modification ((ccU.reindex pur[O.over U]).comp κU).toStrongTrans
      (ηU.comp gU).toStrongTrans}
    (hcU : IsScalarChain hgU hσU hσU' ccU modU) (hκU : PicardStackDiagram.IsEquivalence κU) :
    ((cc.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).comp
      D'.chain).IsIsomorphic (D.chain.comp ccU) :=
  hc.slice_square_isIsomorphic
    (overFunctor_arrow_square m mU D.map D'.map D.map_heq D'.map_heq nat)
    D.data D'.data hcU D.isScalarChain D'.isScalarChain hκU

end SliceChainData

end HodgeAtoms.Stack

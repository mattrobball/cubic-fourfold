module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_chain_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_pasting
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsNaturalRestriction.api

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- Equivalence half of `primedNaturalAt` at one object. -/
private theorem primedEquivAt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {XU XV : Type*} [Category* XU] [Category* XV]
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (TV : XV ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (R : XU ⥤ XV)
    (e : TU ⋙ (J.overMapPullback AddCommGrpCat.{w} f).mapArrow ≅ R ⋙ TV)
    (q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
        (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x))
        (PicardStackDiagram.reindexTransition (Over.map f).op
          (quotientPicardRestriction (J.over U) x))
        (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x)))
    (hq : ∀ x, PicardStackDiagram.IsEquivalence (q x))
    (L : XU) :
    PicardStackDiagram.IsEquivalence
      ((q (TU.obj L)).comp (additiveQuotientPushforward (J.over V) (e.app L).hom)) :=
  picardStackDiagram_comp_isEquivalence (hq (TU.obj L))
    (additiveQuotientPushforward_iso_isEquivalence (J.over V) (e.app L))

set_option linter.style.haveILetI false in
/-- Naturality square for `primedNaturalAt` at one morphism: paste the `q`
square with the truncation-isomorphism square. -/
private theorem primedNaturalSquare
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {XU XV : Type*} [Category* XU] [Category* XV]
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (TV : XV ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (R : XU ⥤ XV)
    (e : TU ⋙ (J.overMapPullback AddCommGrpCat.{w} f).mapArrow ≅ R ⋙ TV)
    (q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
        (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x))
        (PicardStackDiagram.reindexTransition (Over.map f).op
          (quotientPicardRestriction (J.over U) x))
        (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x)))
    (hq : ∀ x, PicardStackDiagram.IsEquivalence (q x))
    (hsq : ∀ {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (s : x ⟶ x'),
      (((additiveQuotientPushforward (J.over U) s).reindex (Over.map f).op).comp
        (q x')).IsIsomorphic
        ((q x).comp (additiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map s))))
    {K L : XU} (g : K ⟶ L) :
    (((additiveQuotientPushforward (J.over U) (TU.map g)).reindex (Over.map f).op).comp
      ((q (TU.obj L)).comp (additiveQuotientPushforward (J.over V) (e.app L).hom))).IsIsomorphic
      (((q (TU.obj K)).comp (additiveQuotientPushforward (J.over V) (e.app K).hom)).comp
        (additiveQuotientPushforward (J.over V) (TV.map (R.map g)))) :=
  (picardStackMorphism_comparison_of_squares (Over.map f).op
    (P := fun L => PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
    (Q := fun L => PicardStackDiagram.ofArrow (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (TU.obj L)))
    (L := fun L => PicardStackDiagram.ofArrow (J.over V) (TV.obj (R.obj L)))
    (hP := fun L => quotientPicardRestriction (J.over U) (TU.obj L))
    (hQ := fun L => quotientPicardRestriction (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (TU.obj L)))
    (hL := fun L => quotientPicardRestriction (J.over V) (TV.obj (R.obj L)))
    (fun {K L} g => additiveQuotientPushforward (J.over U) (TU.map g))
    (fun {K L} g => additiveQuotientPushforward (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map (TU.map g)))
    (fun {K L} g => additiveQuotientPushforward (J.over V) (TV.map (R.map g)))
    (fun L => q (TU.obj L))
    (fun L => additiveQuotientPushforward (J.over V) (e.app L).hom)
    (fun L => hq (TU.obj L))
    (fun L => additiveQuotientPushforward_iso_isEquivalence (J.over V) (e.app L))
    (fun {K L} g => hsq (TU.map g))
    (truncationIso_picardComparison_spec (J.over V)
      (fun L => (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (TU.obj L))
      (fun L => TV.obj (R.obj L))
      (fun {K L} g => (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map (TU.map g))
      (fun {K L} g => TV.map (R.map g))
      (fun L => e.app L) (fun {K L} g => e.hom.naturality g)
      (fun {K L} g => additiveQuotientPushforward (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map (TU.map g)))
      (fun {K L} g => additiveQuotientPushforward (J.over V) (TV.map (R.map g)))
      (fun {K L} g => additiveQuotientPushforward_spec (J.over V) _)
      (fun {K L} g => additiveQuotientPushforward_spec (J.over V) _)).2).2 g

set_option linter.style.haveILetI false in
/-- Naturality component of `primedNaturalAt`, in the let-bound form of
`isNaturalRestriction_def`. -/
private theorem primedNaturalComponent
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {XU XV : Type*} [Category* XU] [Category* XV]
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (TV : XV ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (R : XU ⥤ XV)
    (e : TU ⋙ (J.overMapPullback AddCommGrpCat.{w} f).mapArrow ≅ R ⋙ TV)
    (q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
        (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x))
        (PicardStackDiagram.reindexTransition (Over.map f).op
          (quotientPicardRestriction (J.over U) x))
        (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x)))
    (hq : ∀ x, PicardStackDiagram.IsEquivalence (q x))
    (hsq : ∀ {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (s : x ⟶ x'),
      (((additiveQuotientPushforward (J.over U) s).reindex (Over.map f).op).comp
        (q x')).IsIsomorphic
        ((q x).comp (additiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map s)))) :
    ∀ {K L : XU} (g : K ⟶ L),
      let f' := (Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm).inv.app K ≫ R.map g ≫
        (Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm).hom.app L
      let reindexedMap := ((additiveQuotientPushforward (J.over U) (TU.map g)).reindex (Over.map f).op)
      let restrictedMap := additiveQuotientPushforward (J.over V) (TV.map f')
      (reindexedMap.comp ((q (TU.obj L)).comp
        (additiveQuotientPushforward (J.over V) (e.app L).hom))).IsIsomorphic
        (((q (TU.obj K)).comp (additiveQuotientPushforward (J.over V) (e.app K).hom)).comp
          restrictedMap) := by
  intro K L g
  convert primedNaturalSquare J f TU TV R e q hq hsq g using 2
  dsimp only
  have hfac :
      (Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm).inv.app K ≫ R.map g ≫
        (Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm).hom.app L = R.map g :=
    NatIso.naturality_1 (Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm) g
  rw [congrArg TV.map hfac]

set_option linter.style.haveILetI false in
/-- Naturality half of `primedCompatibilityAt`: the composite `q` followed by
pushforward of `e` is a natural restriction along `Over.map f`. -/
theorem primedNaturalAt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {XU XV : Type*} [Category* XU] [Category* XV]
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (TV : XV ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (R : XU ⥤ XV)
    (e : TU ⋙ (J.overMapPullback AddCommGrpCat.{w} f).mapArrow ≅ R ⋙ TV)
    (q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
        (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x))
        (PicardStackDiagram.reindexTransition (Over.map f).op
          (quotientPicardRestriction (J.over U) x))
        (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x)))
    (hq : ∀ x, PicardStackDiagram.IsEquivalence (q x))
    (hsq : ∀ {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (s : x ⟶ x'),
      (((additiveQuotientPushforward (J.over U) s).reindex (Over.map f).op).comp
        (q x')).IsIsomorphic
        ((q x).comp (additiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map s)))) :
    PicardStackDiagram.IsNaturalRestriction (Over.map f).op R R
      (Q := 𝟭 XU) (Q' := 𝟭 XV)
      (Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm)
      (H := fun L => PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
      (H' := fun L => PicardStackDiagram.ofArrow (J.over V) (TV.obj L))
      (h := fun L => quotientPicardRestriction (J.over U) (TU.obj L))
      (h' := fun L => quotientPicardRestriction (J.over V) (TV.obj L))
      (fun {K L} g => additiveQuotientPushforward (J.over U) (TU.map g))
      (fun {K L} g => additiveQuotientPushforward (J.over V) (TV.map g))
      (fun L => (q (TU.obj L)).comp (additiveQuotientPushforward (J.over V) (e.app L).hom)) := by
  rw [PicardStackDiagram.isNaturalRestriction_def]
  constructor
  · intro L
    exact primedEquivAt J f TU TV R e q hq L
  · intro K L g
    convert primedNaturalComponent J f TU TV R e q hq hsq (K := K) (L := L) g using 2

end HodgeAtoms.Stack

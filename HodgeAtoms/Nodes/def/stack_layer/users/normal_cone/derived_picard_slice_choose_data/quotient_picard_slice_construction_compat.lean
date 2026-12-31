module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_compat
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The slice restriction family selected as a whole, together with its
compatibility witness, from `quotientPicard_slicePushforwardCompat`: one
choice for the entire family over all arrows at once, not independent
per-arrow or per-object choices of braided fibre structures. Its
properties are `quotientPicard_sliceConstructionCompat`. Other files use
this definition and that lemma; they do not choose from the existence
theorem themselves. -/
noncomputable def quotientPicardSliceCompatFamily
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U) (S.mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op
            (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U) (S.mapArrow.obj d)) :=
  Classical.choose (quotientPicard_slicePushforwardCompat J U)

/-- The slice family selected as a whole from
`quotientPicard_slicePushforwardCompat` has the quotient stack slice
restriction as underlying strong transformation at every arrow, and
commutes with additive quotient pushforwards up to invertible monoidal
modifications. No compatibility is claimed for a family assembled from
independent per-arrow or per-object braided choices: twisting one
component's tensor comparison by a normalized cocycle can remain braided
and site-natural yet break pushforward compatibility. -/
@[blueprint "quotient_picard_slice_construction_compat"]
theorem quotientPicard_sliceConstructionCompat
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    let η := quotientPicardSliceCompatFamily J U
    (∀ d, (η d).toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U) ∧
      (∀ {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
        (p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
          (quotientPicardRestriction J d) (quotientPicardRestriction J e))
        (pU : (PicardStackDiagram.ofArrow (J.over U) (S.mapArrow.obj d)).Hom
          (PicardStackDiagram.ofArrow (J.over U) (S.mapArrow.obj e))
          (quotientPicardRestriction (J.over U) (S.mapArrow.obj d))
          (quotientPicardRestriction (J.over U) (S.mapArrow.obj e))),
        IsAdditiveQuotientPushforward J sq p →
        IsAdditiveQuotientPushforward (J.over U) (S.mapArrow.map sq) pU →
        ((p.reindex (Over.forget U).op).comp (η e)).IsIsomorphic ((η d).comp pU)) :=
  ⟨(Classical.choose_spec (quotientPicard_slicePushforwardCompat J U)).1,
    (Classical.choose_spec (quotientPicard_slicePushforwardCompat J U)).2.1⟩

/-- The braided fibre structures of the selected family are the selected slice
braided structures. -/
theorem quotientPicardSliceCompatFamily_braided
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    ∀ d X, HEq ((quotientPicardSliceCompatFamily J U d).braided X)
      (quotientPicard_sliceBraidedSel J U d X.as.unop) :=
  (Classical.choose_spec (quotientPicard_slicePushforwardCompat J U)).2.2

end HodgeAtoms.Stack

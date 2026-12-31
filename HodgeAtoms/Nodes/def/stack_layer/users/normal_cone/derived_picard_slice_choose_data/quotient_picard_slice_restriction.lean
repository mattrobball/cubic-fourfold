module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_construction_compat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Arrow-level slice restriction with its additive structure: the family
`quotientPicardSliceCompatFamily`, selected as a whole together with its
compatibility witness from `quotientPicard_slicePushforwardCompat`, as
packaged by `quotientPicard_sliceConstructionCompat`. It is not assembled
from independent per-arrow or per-object braided choices, which need not
commute with additive quotient pushforwards. -/
noncomputable def quotientPicardSliceRestriction
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U) (S.mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U) (S.mapArrow.obj d)) :=
  quotientPicardSliceCompatFamily J U

theorem quotientPicardSliceRestriction_eq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
      (quotientPicardSliceRestriction J U d).toStrongTrans =
        abelianQuotientStackSliceRestriction J d.left d.right d.hom U :=
  (quotientPicard_sliceConstructionCompat J U).1

/-- The braided fibre structures of the selected slice restriction family are
the selected slice braided structures `quotientPicard_sliceBraidedSel`. -/
theorem quotientPicardSliceRestriction_braided
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    ∀ d X, HEq ((quotientPicardSliceRestriction J U d).braided X)
      (quotientPicard_sliceBraidedSel J U d X.as.unop) :=
  quotientPicardSliceCompatFamily_braided J U

/-- The selected family satisfies the full compatibility: its underlying
strong transformations are the quotient stack slice restrictions, and it
commutes with additive quotient pushforwards up to invertible monoidal
modifications, by `quotientPicard_sliceConstructionCompat`. -/
theorem quotientPicardSliceRestriction_compat
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    let η := quotientPicardSliceRestriction J U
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
  quotientPicard_sliceConstructionCompat J U

/-- The selected additive restriction is an equivalence and intertwines pushforward. -/
theorem quotientPicardSliceRestriction_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    let η := quotientPicardSliceRestriction J U
    (∀ d, PicardStackDiagram.IsEquivalence (η d)) ∧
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
  ⟨quotientPicard_sliceEquivalence J U (quotientPicardSliceRestriction J U)
    (quotientPicardSliceRestriction_eq J U),
    (quotientPicardSliceRestriction_compat J U).2⟩

/-- Package the specified restriction with its equivalence and naturality laws. -/
theorem quotientPicardSliceRestriction_witness
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    ∃ η : ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U) (S.mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U) (S.mapArrow.obj d)),
      η = quotientPicardSliceRestriction J U ∧
      (∀ d, PicardStackDiagram.IsEquivalence (η d)) ∧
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
  ⟨quotientPicardSliceRestriction J U, rfl, quotientPicardSliceRestriction_spec J U⟩

/-- The quotient stack slice restriction lifts to a family of additive equivalences
between quotient Picard stack diagrams that commutes with additive quotient pushforwards
up to invertible monoidal modifications. -/
@[blueprint "quotient_picard_slice_restriction"]
theorem quotientPicard_sliceRestriction
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)] :
    let S := J.overPullback AddCommGrpCat.{w} U
    ∃ η : ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U) (S.mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U) (S.mapArrow.obj d)),
      (∀ d, (η d).toStrongTrans = abelianQuotientStackSliceRestriction J d.left d.right d.hom U) ∧
      (∀ d, PicardStackDiagram.IsEquivalence (η d)) ∧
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
  ⟨quotientPicardSliceRestriction J U, quotientPicardSliceRestriction_eq J U,
    quotientPicardSliceRestriction_spec J U⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedSliceUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.reindexCompComparison.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    {U V : C} (j : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type 1)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type 1)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type 1)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type 1)]

set_option quotPrecheck false in
local notation "pull" => J.overMapPullback AddCommGrpCat.{1} j
local notation "res(" a ")" => abelianQuotientStackOverMapRestriction J j (Arrow.left a) (Arrow.right a) (Arrow.hom a)
local notation "sl(" a "," q ")" => abelianQuotientStackSliceRestriction J (Arrow.left a) (Arrow.right a) (Arrow.hom a) q

/-- The prescribed restriction along a map of slices commutes with quotient pushforward. -/
theorem quotientOverMapNatural {x y : Arrow (Sheaf (J.over U) AddCommGrpCat.{1})} (s : x ⟶ y) :
    Nonempty ((Over.map j).op.toPseudofunctor.whiskerLeft
        (additiveQuotientPushforward (J.over U) s).toStrongTrans ≫ res(y) ≅
      res(x) ≫ (additiveQuotientPushforward (J.over V) ((pull).mapArrow.map s)).toStrongTrans) := by
  obtain ⟨q, hq, -, hnat, -⟩ := quotientPicardOverMapRestriction_concrete J j
  rw [← hq y, ← hq x]
  obtain ⟨m, hm, -⟩ := hnat s
  exact iso_of_modification_isIso_app m hm

/-- The two successive quotient restrictions agree with the direct one after transport. -/
theorem quotientOverMapComposite (d : Arrow (Sheaf J AddCommGrpCat.{1})) :
    let G := J.overPullback AddCommGrpCat.{1} U
    let c := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{1} j).symm)
    let i := (PicardStackDiagram.reindexCompComparison (Over.forget U).op (Over.map j).op
      (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)).toStrongTrans
    Nonempty (((i ≫ (Over.map j).op.toPseudofunctor.whiskerLeft sl(d,U)) ≫ res(G.mapArrow.obj d)) ≫
      (additiveQuotientPushforward (J.over V) (c.hom.app d)).toStrongTrans ≅ sl(d,V)) := by
  intro G c i
  obtain ⟨q, hq, -, -, hc⟩ := quotientPicardOverMapRestriction_concrete J j
  have h := hc d
  rw [PicardStackDiagram.isCompositeRestriction_def] at h
  obtain ⟨m, hm, -⟩ := h
  rw [← hq (G.mapArrow.obj d), ← quotientPicardSliceRestriction_eq J U d,
    ← quotientPicardSliceRestriction_eq J V d]
  exact iso_of_modification_isIso_app m hm

end HodgeAtoms.Stack.CotangentLocal

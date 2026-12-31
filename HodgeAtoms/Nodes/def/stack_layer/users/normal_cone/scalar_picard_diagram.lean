module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.multiplicative_scalar_restriction_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The section monoids of a ring presheaf, as one-object categories. -/
abbrev scalarMonoids {C : Type*} [Category* C] (O : Cᵒᵖ ⥤ RingCat) :=
  O ⋙ forget₂ RingCat SemiRingCat ⋙ forget₂ SemiRingCat MonCat ⋙ MonCat.toCat

namespace PicardStackDiagram

/-- The identity and composition coherences of the diagram preserve the monoidal structures. -/
def MonoidalCoherences {B : Type*} [Category* B] (H : PicardStackDiagram B)
    (h : H.Transition) : Prop :=
  (∀ U,
    letI := H.monoidal U
    letI := h (𝟙 U)
    NatTrans.IsMonoidal (show (H.diagram.map (𝟙 U)).toFunctor ⟶ 𝟭 (H.diagram.obj U) from
      (H.diagram.mapId U).hom.toNatTrans)) ∧
  ∀ {U V W} (f : U ⟶ V) (g : V ⟶ W),
    letI := H.monoidal U
    letI := H.monoidal V
    letI := H.monoidal W
    letI := h f
    letI := h g
    letI := h (f ≫ g)
    NatTrans.IsMonoidal (show (H.diagram.map (f ≫ g)).toFunctor ⟶
       (H.diagram.map f).toFunctor ⋙ (H.diagram.map g).toFunctor from
      (H.diagram.mapComp f g).hom.toNatTrans)

end PicardStackDiagram

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

/-- Under the slice sheafification hypotheses, a symmetric monoidal scalar diagram together
with a specified additive equivalence from its pure restrictions to the quotient diagram
presents the quotient of a module arrow when each scalar action commutes with the fibre
component of that equivalence by the quotient pushforward of the restricted multiplication
maps. -/
@[blueprint "scalar_picard_diagram"]
def IsScalarPicardDiagram (d : Arrow (SheafOfModules.{w} O))
    (H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : H.Transition)
    (η : ((H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))) : Prop :=
  H.MonoidalCoherences h ∧ PicardStackDiagram.IsEquivalence η ∧
  ∀ (U : C) (s : O.obj.obj (op U)),
    let A := (SheafOfModules.toSheaf O).obj d.left
    let B := (SheafOfModules.toSheaf O).obj d.right
    let d' := (SheafOfModules.toSheaf O).map d.hom
    let R := J.overPullback AddCommGrpCat.{w} U
    let s₀ := _root_.SheafOfModules.sliceSMul d.left U s
    let s₁ := _root_.SheafOfModules.sliceSMul d.right U s
    ∃ comm : R.map d' ≫ s₁ = s₀ ≫ R.map d',
      let φ := (η.toStrongTrans.app ⟨op U⟩).toFunctor
      let a := (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)
      let push : sliceQuotientObjects J A B d' U ⥤ sliceQuotientObjects J A B d' U :=
        QuotientObject.pushforward (J := J.over U) s₀ s₁ comm
      Nonempty ((H.diagram.map a.toLoc).toFunctor ⋙ φ ≅ φ ⋙ push)

/-- The comparison in a scalar Picard presentation is an equivalence. -/
theorem IsScalarPicardDiagram.isEquivalence {d : Arrow (SheafOfModules.{w} O)}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {η : ((H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))}
    (hd : IsScalarPicardDiagram d H h η) :
    PicardStackDiagram.IsEquivalence η :=
  hd.2.1

end HodgeAtoms.Stack

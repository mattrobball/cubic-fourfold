module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The quotient-atlas cell together with its quotient transformation, comparison and
tautological component label. -/
@[blueprint "stack_action_quotient_labelled_cell_witness"]
structure StackActionQuotientLabelledCellWitness {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (p a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
    (hp : p = groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
    (ha : a = (trivialDmStackGroupAction T F).smul) where
  /-- The 2-cell between the projection and action quotients. -/
  cell :
    (p ≫ (stackActionQuotientAtlasMap G F
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).left :
        (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
          (stackActionQuotient G F
            (trivialCoherentAction (yonedaGrp.obj G) F.val)).X.toSchPseudofunctor) ≅
      a ≫ (stackActionQuotientAtlasMap G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
  /-- The transformation into the concrete quotient's slice presentation. -/
  quotient :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let p₀ := (Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
    let Z := (stackActionQuotientSlicePresentation G F A).1
    A.action ⟶ p₀.comp Z
  /-- The quotient transformation is the canonical quotient cocone of the torsor presentation:
  the identity of the presentation (transported along the restriction of the trivial action
  along the identity of `G`) satisfies the torsor quotient cocone evaluation for it. So at
  every torsor object and labelled section `s`, the object is identified with the transformation
  evaluated at the image of `s`, compatibly with labelled arrows and torsor morphisms; the labels
  of `quotient` are therefore the translations of the torsor, not an arbitrary homomorphism. -/
  quotient_canonical :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let Zs : FppfSliceStack S :=
      ⟨P.1, stackActionQuotient_isStack G F A P.1 P.2.val P.2.property⟩
    IsTorsorQuotientCoconeEvaluation (𝟙 G) F Zs A quotient
      ((trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val).symm ▸ 𝟙 P.1)
  /-- The comparison induced by restricting the quotient transformation to identity labels. -/
  comparison :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let Q := stackActionQuotient G F A
    let t : StackInGroupoids.Hom (OnBase F).X Q.X :=
      (stackActionQuotientAtlasMap G F A).left
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let Z := (stackActionQuotientSlicePresentation G F A).1
    let j' : F.val ⟶ Z := A.restrict ▸ identityLabelProjection G Z ▸ J.whiskerLeft quotient
    Pseudofunctor.CoGrothendieck.map t ⋙ sliceExtensionTotalComparison Z ≅
      sliceExtensionTotalComparison F.val ⋙ Pseudofunctor.CoGrothendieck.map j'
  /-- The comparison preserves the identity base map. -/
  comparison_lifts :
    let Z := (stackActionQuotientSlicePresentation G F
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).1
    ∀ x, (Pseudofunctor.CoGrothendieck.forget Z).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj x).base) (comparison.hom.app x)
  /-- The comparison conjugates the cell component to the tautological group label. -/
  labelled :
    let Q := stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)
    let t : StackInGroupoids.Hom (OnBase F).X Q.X :=
      (stackActionQuotientAtlasMap G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    let Z := (stackActionQuotientSlicePresentation G F
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).1
    ∀ (V : Scheme.{u})
        (x : CategoricalPullback
          ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
          ((OnBase F).toBase.app ⟨op V⟩).toFunctor),
        let z : Pseudofunctor.CoGrothendieck (OnBase F).X.toSchPseudofunctor := ⟨V, x.snd⟩
        let gT := sliceExtensionActionGroupPoint F.property.1 F.property.2 V x
        let g := ((yonedaGrp.map e.hom).app (op x.snd.1.base)).hom gT
        let canonical :
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t) ≅
            (trivialDmStackGroupAction T F).smul ≫ t :=
          hp ▸ ha ▸ cell
        let m := ((Pseudofunctor.StrongTrans.isoApp canonical ⟨op V⟩).hom.toNatTrans.app x)
        let m' := m.val
        HEq (comparison.inv.app z ≫ m' ≫ comparison.hom.app z).fiber
          ((trivialActionLabelIso (yonedaGrp.obj G) F.val Z quotient
            x.snd.1.base g x.snd.1.fiber).inv ≫
            ((Z.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app _))

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.stage_full
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- Over a given test point of the base change of stage evaluation, there is a unique
morphism between any two lifts. -/
theorem torusFixedStage_twoFibre_unique (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (U : Scheme.{u})
    (t : (Stack.schemeStack U).toSchPseudofunctor.StrongTrans
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
    (V : Scheme.{u})
    (z z' : (Stack.twoFibreProductStack (D.stageToOriginalOver i).left t).toSchPseudofunctor.obj
      ⟨op V⟩)
    (hz : (Pseudofunctor.ofPresheaf.objEquiv (op V)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (D.stageToOriginalOver i).left t).app
          ⟨op V⟩).toFunctor.obj z) : V ⟶ U) =
      Pseudofunctor.ofPresheaf.objEquiv (op V)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (D.stageToOriginalOver i).left t).app
          ⟨op V⟩).toFunctor.obj z')) : Nonempty (Unique (z ⟶ z')) := by
  let Y := D.diagram.obj ⟨i⟩
  let r := D.stageToOriginalOver i
  let α := (stackUnderlying (Scheme.fppfTopology.over S)).map (D.forget.leg i)
  have ff := torusFixedStage_sliceFullFaithful X A hDM hSep D i
  obtain ⟨e, _⟩ := Stack.StackOver.ofSliceMap_comparison Y.property.1 X.property.1
    Y.property.2 X.property.2 α
  have full : (r.left.app ⟨op V⟩).toFunctor.Full := by
    unfold r
    rw [D.stageToOriginalOver_eq]
    exact Stack.ofSlice_map_full Y.property.1 X.property.1 Y.property.2 X.property.2
      α (fun b => (ff b).1) _ e (op V)
  have faith : (r.left.app ⟨op V⟩).toFunctor.Faithful := by
    unfold r
    rw [D.stageToOriginalOver_eq]
    exact Stack.ofSlice_map_faithful Y.property.1 X.property.1 Y.property.2 X.property.2
      α (fun b => (ff b).2) _ e (op V)
  let s : z.snd ⟶ z'.snd := Pseudofunctor.ofPresheaf.homMk hz
  let φ : z.fst ⟶ z'.fst := (r.left.app ⟨op V⟩).toFunctor.preimage
    (z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map s ≫ z'.iso.inv)
  let m : z ⟶ z' := ⟨φ, s, by
    rw [show (r.left.app ⟨op V⟩).toFunctor.map φ =
        z.iso.hom ≫ (t.app ⟨op V⟩).toFunctor.map s ≫ z'.iso.inv from
      (r.left.app ⟨op V⟩).toFunctor.map_preimage _]
    rw [Category.assoc]
    refine congrArg (z.iso.hom ≫ ·) ?_
    calc ((t.app ⟨op V⟩).toFunctor.map s ≫ z'.iso.inv) ≫ z'.iso.hom
        = (t.app ⟨op V⟩).toFunctor.map s ≫ (z'.iso.inv ≫ z'.iso.hom) :=
          Category.assoc _ _ _
      _ = (t.app ⟨op V⟩).toFunctor.map s :=
          (congrArg ((t.app ⟨op V⟩).toFunctor.map s ≫ ·) z'.iso.inv_hom_id).trans
            (Category.comp_id _)⟩
  refine ⟨⟨⟨m⟩, fun n => ?_⟩⟩
  have hs : n.snd = m.snd := Discrete.hom_eq
  refine Limits.CategoricalPullback.hom_ext
    ((r.left.app ⟨op V⟩).toFunctor.map_injective ?_) hs
  refine (cancel_mono z'.iso.hom).1 ?_
  refine n.w.trans (Eq.trans ?_ m.w.symm)
  rw [hs]

end HodgeAtoms

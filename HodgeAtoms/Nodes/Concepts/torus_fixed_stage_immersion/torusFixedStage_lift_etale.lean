module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AffineScheme

import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.two_fibre_unique

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Lifting a scheme point to a fixed stage is stable under restriction and descends along jointly surjective étale families. -/
theorem torusFixedStage_lift_etale
    {S : Scheme.{u}} [IsLocallyNoetherian S] {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLft : Stack.dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (U : Scheme.{u})
    (t : (Stack.schemeStack U).toSchPseudofunctor.StrongTrans
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor) :
    let Φ (V : Scheme.{u}) (a : V ⟶ U) :=
      ∃ w : (Stack.twoFibreProductStack (D.stageToOriginalOver i).left t).toSchPseudofunctor.obj
          ⟨op V⟩,
        (Pseudofunctor.ofPresheaf.objEquiv (op V)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (D.stageToOriginalOver i).left t).app
            ⟨op V⟩).toFunctor.obj w) : V ⟶ U) = a
    (∀ (V W : Scheme.{u}) (a : V ⟶ U) (f : W ⟶ V), Φ V a → Φ W (f ≫ a)) ∧
      (∀ (V : Scheme.{u}) (a : V ⟶ U) (ι : Type u) (W : ι → Scheme.{u}) (e : ∀ i, W i ⟶ V),
        (∀ i, Etale (e i)) → (∀ v : V, ∃ i, v ∈ Set.range (e i)) →
        (∀ i, Φ (W i) (e i ≫ a)) → Φ V a) := by
  dsimp only
  constructor
  · rintro V W a f ⟨w, hw⟩
    refine ⟨((((Stack.twoFibreProductStack (D.stageToOriginalOver i).left t).toSchPseudofunctor).map
      f.op.toLoc).toFunctor).obj w, ?_⟩
    have hnat : Pseudofunctor.ofPresheaf.objEquiv (op W)
        ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (D.stageToOriginalOver i).left t).app ⟨op W⟩).toFunctor).obj
          (((((Stack.twoFibreProductStack (D.stageToOriginalOver i).left t).toSchPseudofunctor).map
            f.op.toLoc).toFunctor).obj w)) =
        f ≫ Pseudofunctor.ofPresheaf.objEquiv (op V)
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (D.stageToOriginalOver i).left t).app ⟨op V⟩).toFunctor).obj w) :=
      Pseudofunctor.ofPresheaf.eq_of_hom
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (D.stageToOriginalOver i).left t).naturality f.op.toLoc).hom.toNatTrans.app w)
    exact hnat.trans (congrArg (fun x => f ≫ x) hw)
  · intro V a ι W e het hcov hΦ
    let r := D.stageToOriginalOver i
    let F := (Stack.twoFibreProductStack r.left t).toSchPseudofunctor
    let G := (Stack.schemeStack U).toSchPseudofunctor
    let τ : F ⟶ G := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r.left t
    have hη : ∀ Y : Scheme.{u}, (τ.app (.mk (op Y))).toFunctor.FullyFaithful := by
      intro Y
      haveI : IsDiscrete ((Stack.schemeStack U).toSchPseudofunctor.obj (.mk (op Y))) := by
        rw [Stack.schemeStack_toSchPseudofunctor]
        infer_instance
      refine
        { preimage := fun {x y} s => ?_
          map_preimage := fun {x y} s => ?_
          preimage_map := fun {x y} m => ?_ }
      · have hpt : Pseudofunctor.ofPresheaf.objEquiv (op Y)
            ((τ.app (.mk (op Y))).toFunctor.obj x) =
            Pseudofunctor.ofPresheaf.objEquiv (op Y)
            ((τ.app (.mk (op Y))).toFunctor.obj y) :=
          Pseudofunctor.ofPresheaf.eq_of_hom s
        exact (Classical.choice
          (torusFixedStage_twoFibre_unique X A hDM hSep D i U t Y x y hpt)).default
      · exact Subsingleton.elim _ _
      · have hpt : Pseudofunctor.ofPresheaf.objEquiv (op Y)
            ((τ.app (.mk (op Y))).toFunctor.obj x) =
            Pseudofunctor.ofPresheaf.objEquiv (op Y)
            ((τ.app (.mk (op Y))).toFunctor.obj y) :=
          Pseudofunctor.ofPresheaf.eq_of_hom ((τ.app (.mk (op Y))).toFunctor.map m)
        obtain ⟨u⟩ := torusFixedStage_twoFibre_unique X A hDM hSep D i U t Y x y hpt
        haveI : Subsingleton (x ⟶ y) :=
          ⟨fun a b => (u.uniq a).trans (u.uniq b).symm⟩
        exact Subsingleton.elim _ _
    let z : G.obj (.mk (op V)) := (Pseudofunctor.ofPresheaf.objEquiv (op V)).symm a
    have hzpt : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op V) z = a := by
      dsimp only [z]
      exact Equiv.apply_symm_apply
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op V) :
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj (.mk (op V)) ≃ (V ⟶ U)) a
    have hPre : Presieve.ofArrows W e ∈ AlgebraicGeometry.Scheme.fppfPrecoverage V :=
      (AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff
        (P := (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation :
          MorphismProperty Scheme.{u}))).mpr
        ⟨hcov, fun j => ⟨inferInstance, inferInstance⟩⟩
    have hTop : Sieve.ofArrows W e ∈ AlgebraicGeometry.Scheme.fppfTopology V :=
      CategoryTheory.Precoverage.generate_mem_toGrothendieck hPre
    haveI : F.IsStack Scheme.fppfTopology :=
      (Stack.twoFibreProductStack r.left t).isStack
    have hFfor : F.IsStackFor (Presieve.ofArrows W e) :=
      CategoryTheory.Pseudofunctor.isStackFor F (Presieve.ofArrows W e) hTop
    haveI : (F.toDescentData e).EssSurj :=
      ((CategoryTheory.Pseudofunctor.isStackFor_ofArrows_iff F e).mp hFfor).essSurj
    haveI : G.IsStack Scheme.fppfTopology := (Stack.schemeStack U).isStack
    have hGfor : G.IsStackFor (Presieve.ofArrows W e) :=
      CategoryTheory.Pseudofunctor.isStackFor G (Presieve.ofArrows W e) hTop
    haveI : (G.toDescentData e).IsEquivalence :=
      (CategoryTheory.Pseudofunctor.isStackFor_ofArrows_iff G e).mp hGfor
    have hGff : (G.toDescentData e).FullyFaithful :=
      Functor.FullyFaithful.ofFullyFaithful (G.toDescentData e)
    have hz : ∀ j : ι, (τ.app (.mk (op (W j)))).toFunctor.essImage
        ((G.map (e j).op.toLoc).toFunctor.obj z) := by
      intro j
      obtain ⟨w, hw⟩ := hΦ j
      refine ⟨w, ⟨Pseudofunctor.ofPresheaf.isoMk ?_⟩⟩
      calc
        Pseudofunctor.ofPresheaf.objEquiv (op (W j))
            ((τ.app (.mk (op (W j)))).toFunctor.obj w) = e j ≫ a := hw
        _ = Pseudofunctor.ofPresheaf.objEquiv (op (W j))
            ((G.map (e j).op.toLoc).toFunctor.obj z) := by
          have hmap : Pseudofunctor.ofPresheaf.objEquiv (op (W j))
              ((G.map (e j).op.toLoc).toFunctor.obj z) =
              (yoneda.obj U).map (e j).op
                (Pseudofunctor.ofPresheaf.objEquiv (op V) z) :=
            Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
              (P := yoneda.obj U) ((e j).op.toLoc) z
          exact (hmap.trans (congrArg ((yoneda.obj U).map (e j).op) hzpt)).symm
    have hmem : (τ.app (.mk (op V))).toFunctor.essImage z :=
      CategoryTheory.Pseudofunctor.StrongTrans.mem_essImage_of_toDescentData
        (f := e) τ hη hGff z hz
    obtain ⟨w, hwis⟩ := hmem
    obtain ⟨iso⟩ := hwis
    refine ⟨w, ?_⟩
    exact (Pseudofunctor.ofPresheaf.eq_of_hom iso.hom).trans hzpt

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- A naturality square on a chain arrow is invariant under replacing both chain
representatives by their isomorphic localized representatives. -/
@[blueprint "picard_localized_chain_square"]
theorem localizedChainSquare
    {B B' X X' D D' : Type*} [Category* B] [Category* B'] [Category* X] [Category* X']
    [Category* D] [Category* D']
    (k : B' ⥤ B) (R : X ⥤ X') (Q : X ⥤ D) (Q' : X' ⥤ D')
    {H : X → PicardStackDiagram B} {H' : X' → PicardStackDiagram B'}
    {h : ∀ K, (H K).Transition} {h' : ∀ K, (H' K).Transition}
    (F : LocalizedMaps H h Q.obj) (F' : LocalizedMaps H' h' Q'.obj)
    (chain : LocalizedMaps H h id) (chain' : LocalizedMaps H' h' id)
    (η : ∀ K, ((H K).reindex k).Hom (H' (R.obj K))
      (reindexTransition k (h K)) (h' (R.obj K)))
    {K L : X} (g : K ⟶ L)
    (source : (@F K L (Q.map g)).IsIsomorphic (@chain K L g))
    (target : (@F' (R.obj K) (R.obj L) (Q'.map (R.map g))).IsIsomorphic
      (@chain' (R.obj K) (R.obj L) (R.map g)))
    (square : (((@chain K L g).reindex k).comp (η L)).IsIsomorphic
      ((η K).comp (@chain' (R.obj K) (R.obj L) (R.map g)))) :
    (((@F K L (Q.map g)).reindex k).comp (η L)).IsIsomorphic
      ((η K).comp (@F' (R.obj K) (R.obj L) (Q'.map (R.map g)))) := by
  let left := @F K L (Q.map g)
  let leftChain := @chain K L g
  let right := @F' (R.obj K) (R.obj L) (Q'.map (R.map g))
  let rightChain := @chain' (R.obj K) (R.obj L) (R.map g)
  obtain ⟨a, ha, haMonoidal⟩ := source
  obtain ⟨b, hb, hbMonoidal⟩ := target
  obtain ⟨s, hs, hsMonoidal⟩ := square
  let base := k.toPseudofunctor
  let reindexed : Pseudofunctor.StrongTrans.Modification (left.reindex k).toStrongTrans
      (leftChain.reindex k).toStrongTrans :=
    { app X := a.app (base.obj X)
      naturality f := a.naturality (base.map f) }
  let leftMod := Pseudofunctor.StrongTrans.whiskerRight ⟨reindexed⟩ (η L).toStrongTrans
  let rightIso := Pseudofunctor.StrongTrans.isoMk (fun X => by
    have := hb X
    exact asIso (b.app X)) (fun f => b.naturality f)
  let rightMod := Pseudofunctor.StrongTrans.whiskerLeft (η K).toStrongTrans rightIso.inv
  refine ⟨(leftMod ≫ ⟨s⟩ ≫ rightMod).as, ?_, ?_⟩
  · intro X
    have := ha (base.obj X)
    have := hb X
    change IsIso ((a.app (base.obj X) ▷ (η L).toStrongTrans.app X) ≫ s.app X ≫
      ((η K).toStrongTrans.app X ◁ (asIso (b.app X)).inv))
    exact (whiskerRightIso (asIso (a.app (base.obj X))) ((η L).toStrongTrans.app X) ≪≫
      @asIso _ _ _ _ (s.app X) (hs X) ≪≫
      whiskerLeftIso ((η K).toStrongTrans.app X) (asIso (b.app X)).symm).isIso_hom
  · intro X
    let Y := base.obj X
    let := (H K).monoidal Y
    let := (H L).monoidal Y
    let : MonoidalCategory (((H K).reindex k).diagram.obj X) := (H K).monoidal Y
    let : MonoidalCategory (((H L).reindex k).diagram.obj X) := (H L).monoidal Y
    let := (H' (R.obj K)).monoidal X
    let := (H' (R.obj L)).monoidal X
    let := (H K).symmetric Y
    let := (H L).symmetric Y
    let : SymmetricCategory (((H K).reindex k).diagram.obj X) := (H K).symmetric Y
    let : SymmetricCategory (((H L).reindex k).diagram.obj X) := (H L).symmetric Y
    let := (H' (R.obj K)).symmetric X
    let := (H' (R.obj L)).symmetric X
    let := (@F K L (Q.map g)).braided Y
    let := (@chain K L g).braided Y
    let := (@F' (R.obj K) (R.obj L) (Q'.map (R.map g))).braided X
    let := (@chain' (R.obj K) (R.obj L) (R.map g)).braided X
    let : ((η K).toStrongTrans.app X).toFunctor.LaxMonoidal :=
      ((η K).braided X).toMonoidal.toLaxMonoidal
    let : ((η L).toStrongTrans.app X).toFunctor.LaxMonoidal :=
      ((η L).braided X).toMonoidal.toLaxMonoidal
    let lhs := (((left.reindex k).comp (η L)).toStrongTrans.app X).toFunctor
    let lhsChain := (((leftChain.reindex k).comp (η L)).toStrongTrans.app X).toFunctor
    let rhs := (((η K).comp right).toStrongTrans.app X).toFunctor
    let rhsChain := (((η K).comp rightChain).toStrongTrans.app X).toFunctor
    let : lhs.LaxMonoidal := (((left.reindex k).comp (η L)).braided X).toMonoidal.toLaxMonoidal
    let : lhsChain.LaxMonoidal :=
      (((leftChain.reindex k).comp (η L)).braided X).toMonoidal.toLaxMonoidal
    let : rhs.LaxMonoidal := (((η K).comp right).braided X).toMonoidal.toLaxMonoidal
    let : rhsChain.LaxMonoidal := (((η K).comp rightChain).braided X).toMonoidal.toLaxMonoidal
    have := haMonoidal Y
    have := hsMonoidal X
    have := hb X
    let e := Cat.Hom.toNatIso (asIso (b.app X))
    have : NatTrans.IsMonoidal e.hom := hbMonoidal X
    let α : lhs ⟶ lhsChain :=
      Functor.whiskerRight (a.app Y).toNatTrans ((η L).toStrongTrans.app X).toFunctor
    let β : lhsChain ⟶ rhsChain := (s.app X).toNatTrans
    let γ : rhsChain ⟶ rhs := Functor.whiskerLeft ((η K).toStrongTrans.app X).toFunctor e.inv
    have hα : NatTrans.IsMonoidal α :=
      @NatTrans.IsMonoidal.whiskerRight _ _ ((H K).monoidal Y) _ _ ((H L).monoidal Y)
        _ _ ((H' (R.obj L)).monoidal X) _ _ (a.app Y).toNatTrans
        (left.braided Y).toMonoidal.toLaxMonoidal (leftChain.braided Y).toMonoidal.toLaxMonoidal
        _ ((η L).braided X).toMonoidal.toLaxMonoidal (haMonoidal Y)
    have hβ : NatTrans.IsMonoidal β := hsMonoidal X
    have hγ : NatTrans.IsMonoidal γ := NatTrans.IsMonoidal.whiskerLeft e.inv
    change NatTrans.IsMonoidal (α ≫ β ≫ γ)
    infer_instance

end HodgeAtoms.Stack.PicardStackDiagram
